import PaletteLimit101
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

/-- The rank clip depends only on density and the original x-bound,
not on the expansion parameter, the tolerance or the roster. -/
def Clip (V:Type) (R:K) (D B:Nat) : Prop :=
  ∀d:Nat,0<d→∀η:K,0<η→∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
  ∀{s:List V} {t:List (Quad V)} {x y:V→K} {Z:Quad V→K×K} {β:K},
      N≤s.length→Raw s t x y Z R→Strong s t d→s.length^2≤D*t.length→
      ¬Coupon B β η ε x (s,t) B

theorem clipping (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:1≤R) (dp:0<D) :
    ∃B:Nat,3<B ∧ Clip V R D B := by
  obtain ⟨L,j⟩:=Array101.Ripple.caps law cg bar cp R D rp dp
  refine ⟨L+4,by omega,?_⟩
  intro d v η ep
  obtain ⟨N,a,δ,b,_,pins⟩:=j d v
  obtain ⟨C,p,tg⟩:=Aperture101.scale_down b (show (0:K)<1 by grind)
  obtain ⟨θ,tp,eq⟩:=Aperture101.scale_down p ep
  obtain ⟨ε,k,tot⟩:=soft_total (V:=V) (List.finRange (L+4)) tp
  refine ⟨N,a,ε,k,?_⟩
  intro s t x y Z β n q r m u
  obtain ⟨F,_,size,h⟩:=pins n q r m
  rcases u.2 with e|⟨M,_,test,f⟩
  · omega
  have hi:=pins_test (M:=M) h b p tg tp eq test
    (tot (M:=M) (fun i=>f i))
  omega

/-- Row mass, with the ambient side length as the scale. -/
def Broad (g k:Nat) (a:Piece V) : Prop :=
  k*k≤g*g*a.2.length

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mint.measure (p:Mint π A H Q d k i₀ s t x y Z F) (h:C∈F)
    (w:Broad G k C) :
    k≤G*C.1.length ∧ C.1.length^2≤(budget A H*budget A H*(G*G))*C.2.length := by
  have sz := p.quota
  have u := (p.sisters.raw _ h).gr.nv.length_le_of_subset
    (l₂:=F.flatMap Prod.fst) (fun _ a=>List.mem_flatMap.mpr ⟨C,h,a⟩)
  have a:=Nat.le_trans u sz
  have b:=(Array101.Hol.Physical.sides (p.sisters.raw _ h).gr).2.2
  rw [Nat.pow_two] at b ⊢
  unfold Broad at w
  constructor
  · have u:=Nat.le_trans w (Nat.mul_le_mul_left _ b)
    rw [show G*G*(C.1.length*C.1.length)=(G*C.1.length)*(G*C.1.length) by ac_rfl] at u
    exact Nat.le_of_not_gt (fun g=>Nat.not_le_of_gt (Nat.mul_self_lt_mul_self g) u)
  apply Nat.le_trans (Nat.mul_le_mul a a)
  rw [show budget A H*k*(budget A H*k)=budget A H*budget A H*(k*k) by ac_rfl,
    Nat.mul_assoc (budget A H*budget A H)]
  exact Nat.mul_le_mul_left _ w

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Clip.safe (p:Clip V (A:K) (budget A H*budget A H*(G*G)) B₀)
    (v:0<d) (ep:0<η) (gp:0<G) :
    ∃N:Nat,0<N ∧ ∃ε:K,0<ε ∧
    ∀{k i:Nat} {s t x y Z F C} {Q:Nat} {β:K},N≤k→
    Mint π A H Q d k i s t x y Z F→C∈F→Broad G k C→
    ¬Coupon B₀ β η ε x C B₀ := by
  obtain ⟨N,pn,ε,pε,u⟩:=p d v η ep
  refine ⟨G*N,Nat.mul_pos gp pn,_,pε,?_⟩
  intro k i s t x y Z F C Q β n mint h broad
  have a:=mint.measure h broad
  have len:=Nat.le_of_mul_le_mul_left (Nat.le_trans n a.1) gp
  exact u len (mint.sisters.raw _ h) (mint.width _ h).2.1 a.2

theorem small_sheet (p:n≤m*m) (q:G*G*n≤k*k) : G*n≤k*m := by
  rcases Nat.le_total (G*m) k with a|a
  · apply Nat.le_trans (Nat.mul_le_mul_left _ p)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ a
  by_cases gp:G=0
  · simp [gp]
  apply Nat.le_of_mul_le_mul_left (c:=G) _ (by omega)
  rw [←Nat.mul_assoc,show G*(k*m)=k*(G*m) by ac_rfl]
  exact Nat.le_trans q (Nat.mul_le_mul_left _ a)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mint.small (p:Mint π A H Q d k i₀ s t x y Z F)
    (z:∀a∈F,¬Broad G k a) :
    G*(F.flatMap Prod.snd).length ≤ budget A H*(k*k) := by
  have q:=p.quota
  rw [all_length] at q ⊢
  rw [←factoring, show budget A H*(k*k)=k*(budget A H*k) by ac_rfl]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ q)
  rw [←factoring]
  apply mass_mono
  intro a m
  have b:=(Array101.Hol.Physical.sides (p.sisters.raw _ m).gr).2.2
  rw [Nat.pow_two] at b
  exact small_sheet b (Nat.le_of_lt (Nat.lt_of_not_le (z a m)))

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mint.fat (p:Mint π A H Q d k i₀ s t x y Z F) (kp:0<k)
    (large:M*(2*B₀)*budget A H<G*v₀)
    (h:v₀*(k*k)≤M*wages B₀ β η ε x F) :
    ∃a∈F,Broad G k a := by
  apply Classical.byContradiction
  intro no
  have c:=p.small (G:=G) (fun a m z=>no ⟨a,m,z⟩)
  have b:=Nat.mul_le_mul_left G (Nat.le_trans h (Nat.mul_le_mul_left M
    (wages_bounds _ _ _ _ _ _).2))
  rw [←Nat.mul_assoc G v₀, show G*(M*(2*B₀*(F.flatMap Prod.snd).length))=
    M*(2*B₀)*(G*(F.flatMap Prod.snd).length) by ac_rfl] at b
  have x:=Nat.le_trans b (Nat.mul_le_mul_left _ c)
  rw [←Nat.mul_assoc (M*(2*B₀))] at x
  exact Nat.not_le_of_gt large (Nat.le_of_mul_le_mul_right x (Nat.mul_pos kp kp))

theorem launch_margin (m:0<M) (a:0<B₀) (b:4*D*budget A H<G)
    (key:M*B₀≤2*D*v₀) : M*(2*B₀)*budget A H<G*v₀ := by
  have u:=Nat.mul_lt_mul_of_pos_right b (Nat.mul_pos m a)
  have v:=Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left G key)
  rw [show (4*D*budget A H)*(M*B₀)= (2*D)*(M*(2*B₀)*budget A H) by
    rw [show 4=(2:Nat)*2 by rfl];ac_rfl,
    show G*(2*D*v₀)=(2*D)*(G*v₀) by ac_rfl] at v
  exact Nat.lt_of_mul_lt_mul_left v

structure Purse (π:Motion.Beacon.Sample V K) (A H G B M v:Nat) : Prop where
  large : M*(2*B)*budget A H<G*v
  side : 0<G
  amount : 0<M
  positive : 3<B
  bound : Clip V (A:K) (budget A H*budget A H*(G*G)) B
  base : Persistent π A H B M v
  limit : Lid π A H B M v

theorem open_purse (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (p:Dense (A:K) D π) (a:0<A) (b:0<D)
    (sizing:4*D*budget A (16*D)<G) :
    ∃B:Nat,3<B ∧ ∀u:Nat,0<u→∃v:Nat,
      u*B≤v ∧ Purse π A (16*D) G B (2*D*u) v := by
  have gp:0<G:=by omega
  have x:=cast_le (K:=K) (show 1≤A from a)
  rw [Semiring.natCast_one] at x
  have t:0<budget A (16*D):=by unfold budget;omega
  obtain ⟨B,k,q⟩:=clipping law cg bar cp x (Nat.mul_pos (Nat.mul_pos t t) (Nat.mul_pos gp gp))
  refine ⟨B,k,?_⟩
  intro u up
  have l:=Nat.mul_assoc (2*D) u B
  obtain ⟨v,w,m,z⟩:=peak p a b B (2*D*u) (u*B) (Nat.le_of_eq l.symm)
  have pm:=Nat.mul_pos (show 0<2*D by omega) up
  have e:=Nat.le_trans (Nat.le_of_eq l) (Nat.mul_le_mul_left _ w)
  exact ⟨v,w,launch_margin pm (by omega) sizing e,gp,pm,k,q,m,z⟩

theorem Purse.roster (v:Purse π A H G B₀ M v₀) :
    ∃Q d:Nat,∃β η:K,0<Q ∧ 0<d ∧ 0<β ∧ 0<η ∧
    ∀N:Nat,∀ε:K,0<ε→∃k i:Nat,∃δ:K,∃s t x y Z F,
      N≤k ∧ 0<k ∧ N≤i ∧ 0<δ ∧ δ≤ε ∧ Mint π A H Q d k i s t x y Z F ∧
      v₀*(k*k) ≤ M*wages B₀ β η δ x F ∧
      (∃a∈F,Broad G k a) ∧
      (∀a∈F,Broad G k a→stamp_value B₀ β η δ x a<B₀) := by
  obtain ⟨Q,d,β,η,a,b,c,e,all⟩:=v.base
  obtain ⟨L,pos,ξ,pξ,f⟩:=v.bound.safe (π:=π) b e v.side
  refine ⟨Q,d,β,η,a,b,c,e,?_⟩
  intro N ε ep
  obtain ⟨δ,pδ,k₁,k₂⟩:∃δ:K,0<δ ∧ δ≤ε ∧ δ≤ξ:=by
    rcases Std.le_total (a:=ε) (b:=ξ) with h|h
    · exact ⟨ε,ep,Std.le_refl _,h⟩
    exact ⟨ξ,pξ,h,Std.le_refl _⟩
  obtain ⟨k,i,s,t,x,y,Z,F,n,o,p,h⟩:=all (N+L) _ pδ
  refine ⟨k,i,δ,s,t,x,y,Z,F,by omega,by omega,by omega,pδ,k₁,p,h,p.fat (by omega) v.large h,?_⟩
  intro a u broad
  have no:=f (β:=β) (by omega) p u broad
  have spec:=(stamp_spec B₀ β η δ x a).1
  apply Nat.lt_of_le_of_ne spec.1
  intro eq
  rw [eq] at spec
  exact no (spec.mono (Std.le_refl _) (Std.le_refl _) k₂)

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.open_purse
#print axioms Aperture101.Burst.Meter.Purse.roster
#print axioms Aperture101.Burst.Meter.Mint.fat
