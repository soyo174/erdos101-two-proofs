import PaletteMulti101
import RippleTransfer101
import ReedPower101
import ReedElevate101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101
open Variation hiding dot
open CapAD101 (Quad mass tick mass_mono mass_const)
open Net hiding At Quad
open Array101.Palette.Scale.Tile (Close Near Point)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {V K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
    {i j : V} {e f z : Quad V} {r u a b σ τ : K} {H n m A N k : Nat}
    {R T : K} {J : Quad V → V}
open Array101.OrderCut (Raw)
variable {E:List V} {L T U B:List (Quad V)} {H₀ G r k' M : Nat}
    {δ:K} {h : Quad V→K} {c : Quad V→Point} {piles:Point→List (Piece V)}

open Array101.Palette (Book)
open Array101.Palette.Scale (zeta)
open Array101.Wave (Strong)
open Array101.Chime (Echoes)
open Aperture101.Motion.Ridge.Hull (Full)
open Aperture101.Motion.Beacon (quota Batch Dense OpeningOne)
variable {D d : Nat} {S:List V} {F:List (Piece V)}

open CapAD101 (mass_nil mass_cons)
variable {u v W Λ B₀ ρ:Nat} {C:Piece V} {event:Piece V→Prop} {grid:List Point}

variable {I:Type} {l:List I}
    {labels:I→List V} {marks:I→List (Quad V)} {cuts:I→Point→List (Piece V)}
    {take:I→Piece V→Prop} {price:I→Nat}

variable {z₀:I} {target gap fee throttle cost:Nat}

open Array101.Wave (link singlemem)
open Array101.Abel (cntSplit)
open Array101.Hol (count select select_in)
open Aperture101.Meridian (name Role)

variable {D₀:List (Quad V×I)} {page:Quad V×I→List (Quad V)} {badge:Quad V→I}
    {w:Quad V→K×K} {Y:V→K} {d₀ η ε : K} {l₀:Quad V×I}

open Array101.Harp (dot dot_linear Scalar)
variable {bb:Quad V→Piece V} {deck:List (Quad V×Piece V)}
    {card:Quad V×Piece V→List (Quad V)}
variable {G₁ G₂:V→Fin m→K} {β γ ζ ξ : K}

open Motion.Foyer (Shadow Pillars Thick Unwinds raw_chart rigid)
open Germ (Ultra)
variable {π:Motion.Beacon.Sample V K} {f:Nat→Ridgeway V K} {c₀:Nat→Piece V}
  {p₀:Nat→K} {YY:Nat→V→K} {WW:Nat→Quad V→K×K} {α:Ultra}

open Array101.Ripple (Soft)
open Germ (Follows bounded same_limit)
open Motion.Foyer (Reads Faint)
open Motion.Ridge.Hull (Chart Seen)
variable {XX:Nat→V→K} {Z₀:Nat→V→Fin m→K} {zz:Nat→V→K} {z₁:V→K}

open Motion.Ridge.Compression (Mode)
open Motion.Foyer (Flicker)
variable {seat:Nat→Quad V} {wave:Nat→Mode V K}
    {φ:Nat→Nat→V} {q₀:Mold K}

open Motion.Beacon (rename renamed)
open Motion.Ridge.Hull (move Size)
open Array101.Chime (depth)
variable {MM:Nat→Fin m→K} {η₁:K}



variable {Q P₀ M₀ b₀ i₀ v₀ : Nat} {value:Piece V→Nat}

variable {p : Point}

open Array101.Hol.Physical (Barrier Cages)
open Array101.Abel (NoCode)
open Motion.Foyer (independent pins_test soft_total)
variable {g₀ h₀:Nat}

variable {L₀ G₀:Nat}

variable {J₁ gross:Nat} {cuts₀:Piece V→Point→List (Piece V)} {take₀:Piece V→Piece V→Prop}

variable {w₀:Runway π A H Q H₀}

variable {Δ : Nat}

variable {β₀ η₀ ε₀:K} {c':Piece V}

open Meridian (tiny tiny_pos tiny_follows)
variable {Z₂:V→Fin (m+3)→K} {Z₃:Nat→V→Fin (m+3)→K} {cs:Nat→Piece V}

variable {ws:Nat→Runway π A H Q H₀} {tick₀:Nat→Piece V→Nat}
  {duty:K→Nat→Piece V→Piece V→Prop}

variable {J₀:Nat} {hot:Piece V→Prop}

open Array101
open Array101.Reed (Height low diff product linked lift_y tall gain crossLift room)
open Array101.Wave (Lift Normed z_link)
open Array101.Hol (yes total_plus total_mono count_total)
open Array101.Abel (selected)
open Meridian (role_distinct)
variable {U₁ V₁:V→K} {S₁:Quad V→K×K} {j₁:Role}
/-- A point linked to two already small labels on one mark
satisfies a small transverse equation, including all residuals. -/
def driftCost (R:K):K:=2*R*((4*R+1)*4+1)

theorem crossed (q:Raw s t x y w R) (v:Height s t x y w)
    (c:Ripple.Near t x U₁ V₁ w S₁ ε) (_p:0<ε) (l:e∈t) (a:Role) (eq:i=name a e)
    (g:∀j:Role,j≠a→Box ε (U₁ (name j e)) ∧ Box ε (V₁ (name j e))) (j:Role):
    rad (Reed.cross x y i (U₁ i) (V₁ i) (name j e))≤driftCost R*ε:=by
  subst i
  let z:=fun i=>V₁ i-(w e).1*U₁ i
  let f:=fun i=> (S₁ e).1*x i+(S₁ e).2
  have lift:Lift t x f (fun _=>(S₁ e).1) (fun _=>(S₁ e).2):=fun _ _ _=>rfl
  have lim (i:Role):Box ε (z (name i e)-f (name i e)):=c e l i
  have w₀(i:Role)(k:i≠a):rad (f (name i e))≤4*ε:=by
    obtain ⟨r,u⟩:=g _ k
    have h:=diff ((rad_box _ _).mpr u) (product (Reed.slope q v l) ((rad_box _ _).mpr r))
    change rad (z (name i e))≤_ at h
    have d:=lim i
    rw [rad_box] at h ⊢
    unfold Box at *
    grind only
  obtain ⟨i,k,n,ip,kp⟩:=Wave.other a
  have b:=Wave.BigNear q lift l n (w₀ k kp) (w₀ i ip) a
  have z₁:rad (z (name a e))≤((4*R+1)*4+1)*ε:=by
    have h:=lim a
    rw [rad_box] at b ⊢
    unfold Box at *
    grind only
  rw [show Reed.cross x y (name a e) (U₁ (name a e)) (V₁ (name a e)) (name j e)=
    (x (name a e)-x (name j e))*z (name a e) by
      unfold Reed.cross z;rw [linked q l,linked q l];grind only]
  rw [driftCost,Semiring.mul_assoc]
  exact product (z_link q (lift_y q) l j a).2 z₁

theorem focusNear (q:Raw s t x y w R) (v:Height s t x y w)
    (c:Ripple.Near t x U₁ V₁ w S₁ ε) (ep:0<ε) (g:Strong s t d) (ns:2≤s.length)
    (few:4*d*count s (fun i=>¬(Box ε (U₁ i)∧Box ε (V₁ i)))<s.length)
    (p:V) (sp:p∈s) :
    s.length≤4*d*count s (fun i=>rad (Reed.cross x y p (U₁ p) (V₁ p) i)≤driftCost R*ε):=by
  let E:=Hol.select t (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem q.gr.nv sp,Nat.one_mul] at a
  rw [singlemem q.gr.nv sp] at j
  have b:s.length≤2*d*E.length:=by
    rw [Nat.mul_assoc];unfold E;change _≤2*(d*count _ _);omega
  let bad:=fun i=>¬(Box ε (U₁ i)∧Box ε (V₁ i))
  let P:=fun i=>rad (Reed.cross x y p (U₁ p) (V₁ p) i)≤driftCost R*ε
  let H:=Hol.select s (fun i=>bad i ∨ P i)
  have pair (e:Quad V) : ∃r:V,e∈E→r∈H ∧ attends e r ∧ r≠p:=by
    by_cases u:e∈E
    · obtain ⟨he,i,_,eq,_⟩:=select_in u
      have nb (k:Role) (n:k≠i):name k e≠p:=eq ▸ role_distinct (q.gr.g.properE _ he) n
      by_cases B:∃k:Role,k≠i ∧ bad (name k e)
      · obtain ⟨k,n,ak⟩:=B
        exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,.inl ak⟩,Meridian.chosen k e,nb k n⟩⟩
      obtain ⟨k,_,_,n,_⟩:=Wave.other i
      have ck:=crossed q v c ep he i eq.symm
        (fun k n=>Classical.byContradiction fun h=>B ⟨k,n,h⟩) k
      exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,.inr ck⟩,Meridian.chosen k e,nb k n⟩⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  have info (e:Quad V) (he:e∈E): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact Meridian.chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈E):= (pair e).choose_spec he
  have n:E.length≤H.length:=by
    refine Abel.charge (m:=H) (f:=f) (q.gr.nd.sublist List.filter_sublist)
      (fun _ h=>(y _ h).1) ?_
    intro e he i hi eq
    have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
    exact Variation.two_labels q.gr q.sh q.gp (select_in he).1 (select_in hi).1 z₁
      (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2
  have l:H.length≤count s bad + count s P:=by
    change count s (fun i=>bad i ∨ P i)≤_
    rw [count_total,count_total,count_total,←total_plus]
    apply total_mono;intro i _;unfold yes;grind
  have r:=Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_trans n l))
  change 4*d*count s bad<s.length at few
  change s.length≤4*d*count s P
  rw [Nat.mul_add] at r
  simp only [Nat.mul_assoc] at few r ⊢
  omega

theorem settleNear {A:K} (q:Raw s t x y w R) (v:Height s t x y w)
    (c:Ripple.Near t x U₁ V₁ w S₁ ε) (ep:0<ε) (g:Strong s t d) (ns:2≤s.length)
    (a:Normed s t x (4*d) A) (al:1≤A)
    (few:4*d*count s (fun i=>¬(Box ε (U₁ i)∧Box ε (V₁ i)))<s.length):
    ∀p∈s,rad (U₁ p)≤gain R*(A*(driftCost R*ε)) ∧ rad (V₁ p)≤gain R*(A*(driftCost R*ε)):=by
  intro p m
  apply tall (p:=p) q v
  exact a.control (crossLift q p _ _) _ (focusNear q v c ep g ns few p m) (by grind) (fun _ _ z=>z)

theorem role_pressure (q:Raw s t x y w R) (j:Role) (p:V→Prop)
    (nz:0<s.length) (u:s.length*s.length≤B₀*count t (fun e=>p (name j e))) :
    s.length≤B₀*count s p:=by
  obtain ⟨i,_,_,ne,_⟩:=Wave.other j
  let E:=Hol.select t (fun e=>p (name j e))
  have c:E.length≤(count s p)*s.length:=by
    change _≤(Hol.select s p).length*s.length
    rw [←Abel.box_length]
    apply Abel.charge (f:=fun e=>(name j e,name i e)) (q.gr.nd.sublist List.filter_sublist)
    · intro e m
      obtain ⟨a,b⟩:=select_in m
      exact Abel.mem_box.mpr ⟨selected.mpr ⟨Meadow.seen q a j,b⟩,Meadow.seen q a i⟩
    intro e me f mf eq
    have a:=(select_in me).1
    have b:=(select_in mf).1
    have j₁:name j e=name j f:=congrArg Prod.fst eq
    have j₂:name i e=name i f:=congrArg Prod.snd eq
    apply Variation.two_labels q.gr q.sh q.gp a b (Meridian.chosen i e) _ (Meridian.chosen j e) _
    · exact role_distinct (q.gr.g.properE _ a) ne
    · rw [j₂];exact Meridian.chosen _ _
    · rw [j₁];exact Meridian.chosen _ _
  apply Nat.le_of_mul_le_mul_right _ nz
  rw [Nat.mul_assoc]
  exact Nat.le_trans u (Nat.mul_le_mul_left _ c)

/-- One role on a positive fraction of marks controls both components
on every label, uniformly over every approximate motion of a fixed bound. -/
theorem complete_near (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R ζ:K) (d B₀:Nat) (rp:1≤R) (lp:1≤ζ)
    (dp:0<d) (bp:0<B₀) (ep:0<ε) :
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y U₁ V₁:V→K} {w S₁:Quad V→K×K},
      N≤s.length→Raw s t x y w R→Height s t x y w→Strong s t d→
      Ripple.Near t x U₁ V₁ w S₁ δ→(∀i∈s,low U₁ V₁ ζ i)→
      ∀i:Role,s.length*s.length≤B₀*count t (fun e=>low U₁ V₁ δ (name i e))→
      ∀i∈s,low U₁ V₁ ε i := by
  obtain ⟨n,_,L,pl,lim⟩:=Wave.force law cg bar cp R d (4*d) (by grind only) dp (by omega)
  have cost:0<gain R*(L*driftCost R):=by
    apply OrderedRing.mul_pos (by unfold gain;grind only)
    apply OrderedRing.mul_pos (by grind only)
    unfold driftCost
    apply OrderedRing.mul_pos <;> grind only
  obtain ⟨ξ,p,g⟩:=Aperture101.scale_down cost ep
  have r:1≤room R (ζ+1):=by
    have :=OrderedRing.mul_nonneg (show 0≤ζ by grind only) (show 0≤R by grind only)
    unfold room;grind only
  obtain ⟨M,_,δ,z,a⟩:=Ripple.surge law cg bar cp _ d B₀ (4*d) r dp bp p
  obtain ⟨η,u,b,j⟩:=fit_margin δ ξ z p
  obtain ⟨γ,q,v,l⟩:=fit_margin η 1 u (by grind only)
  refine ⟨n+M+2,by omega,γ,q,?_⟩
  intro s t x y U V₁ w S₁ sz raw h t₁ valid c i m
  have bnd:=role_pressure raw i (low U V₁ γ) (by omega) m
  have used:=Hol.count_mono s (fun j _=>Reed.low_widen (U:=U) (V₀:=V₁) (Std.le_trans v b) j)
  have few:4*d*count s (fun i=>¬low U V₁ ξ i)<s.length:=by
    apply Nat.lt_of_not_ge
    intro no
    exact Nat.not_lt_of_ge (Nat.le_trans bnd (Nat.mul_le_mul_left _ used))
      (a (by omega) ((Ripple.raised raw h valid l rp lp c).widen (Std.le_trans v b)) t₁ no)
  have z:=settleNear raw h (valid.widen (Std.le_trans v j)) p t₁ (by omega)
    (lim (by omega) raw t₁) pl few
  rw [show gain R*(L*(driftCost R*ξ))=ε by rw [←g];grind only] at z
  exact fun i m=>⟨(rad_box _ _).mp (z _ m).1,(rad_box _ _).mp (z _ m).2⟩

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.crossed
#print axioms Aperture101.Burst.Meter.focusNear
#print axioms Aperture101.Burst.Meter.settleNear
#print axioms Aperture101.Burst.Meter.role_pressure
#print axioms Aperture101.Burst.Meter.complete_near