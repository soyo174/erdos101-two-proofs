import PaletteBasket101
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

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Mint.limit (h:Mint π A H Q H₀ k i₀ s t x y Z F) (p:0<k) :
    F.length ≤ Q*budget A H := by
  have a:=h.quota
  rw [all_length] at a
  have b:mass F (fun _=>k)≤mass F (fun j=>Q*j.1.length) :=
    mass_mono (fun i j=>(h.width i j).2.2.2)
  rw [mass_const,factoring] at b
  have q:=Nat.le_trans b (Nat.mul_le_mul_left Q a)
  rw [←Nat.mul_assoc] at q
  exact Nat.le_of_mul_le_mul_right q p

/-- Test a single parent in a single subdivision, counting rejected
original marks, not occurrences of its children in the grid. -/
def Loss (w:Runway π A H Q H₀) (d r J:Nat) (a:Piece V) (ok:Piece V→Prop) :=
  let z:=zone w.s w.t w.x w.y w.Z r
  ∀piles, Districts w.s a.2 z w.x w.y w.Z A H d (r/d) r piles →
    J*(stock a.2 z piles (fun b=>¬ok b)).length≤w.side*w.side

theorem part_shrink (l:List I) {f g:I→Prop} (h:∀i,f i→g i) :
    (part l f).length≤(part l g).length := by
  induction l with
  | nil=>simp [part]
  | cons i l ih=>
    change (part l f).length≤(part l g).length at ih
    unfold part at ih ⊢
    by_cases b:f i
    · simp [b,h i b,ih]
    by_cases a:g i
    · simpa [a,b] using Nat.le_succ_of_le ih
    simpa [a,b] using ih

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Loss.improve {alt:Piece V→Prop}
    (h:Loss w₀ d r J₀ C hot) (u:∀b,hot b→alt b) :
    Loss w₀ d r J₀ C alt := by
  intro piles y
  apply Nat.le_trans _ (h piles y)
  apply Nat.mul_le_mul_left
  apply part_shrink
  intro e me
  obtain ⟨b,x,q,t⟩:=me
  exact ⟨b,x,q,fun r=>t (u b r)⟩

theorem loose_sum (l:List I) (cost:I→Nat) (p:0<k) (b:l.length≤k)
    (a:∀i∈l,d*k*cost i≤m) :
    d*mass l cost≤m := by
  have u:mass l (fun i=>d*k*cost i) ≤ mass l (fun _=>m):=mass_mono a
  rw [factoring,mass_const] at u
  have q:=Nat.le_trans u (Nat.mul_le_mul_right m b)
  exact Nat.le_of_mul_le_mul_left (by rw [←Nat.mul_assoc,Nat.mul_comm k d];exact q) p

theorem Runway.offer (w:Runway π A H Q H₀) (take:Piece V→Piece V→Prop)
    (p:0<w.side) (b:0<Q) (h:w.F.flatMap Prod.snd ≠ [])
    (pd:0<d) (rd:d≤r)
    (z:∀a∈w.F,Loss w d r (d*(Q*budget A H)) a (take a)) :
    ∃u:Paying w d r,u.take=take ∧ u.frugal := by
  obtain ⟨grid,l,k,u,cuts,q⟩:=w.paid.sisters.mesh _ w.paid.diameter h r d (r/d)
    (Nat.lt_of_lt_of_le pd rd) (Nat.div_pos rd pd)
  refine ⟨⟨grid,cuts,take,l,k,u,q⟩,rfl,?_⟩
  change d*mass grid (cell_scrap w.F cuts take)≤w.side*w.side
  unfold cell_scrap
  rw [Harvest.flip]
  apply loose_sum _ _ (Nat.mul_pos b (show 0<budget A H by unfold budget;omega)) (w.paid.limit p)
  intro a m
  exact Nat.le_trans (Nat.mul_le_mul_left _ ((q _ m).spend_picked _ grid l))
    (z _ m _ (q _ m))

def Costing (w:Runway π A H Q H₀) (price:Piece V→Nat)
    (req:K→Piece V→Piece V→Prop) (d r J B:Nat) (β η γ ε:K) (a:Piece V) :=
  Loss w d r J a (fun b=>price a≤worth B β η ε w.x b ∧ req γ a b)

theorem Costing.relax {r₀:K→Piece V→Piece V→Prop} (x:Costing w₀ value r₀ d r J₀ B₀ β η γ ε C)
    (law:∀a b,r₀ γ a b→r₀ ζ a b) (h:β≤β₀) (p:η₀≤η) :
    Costing w₀ value r₀ d r J₀ B₀ β₀ η₀ ζ ε C :=
  x.improve fun b t=>⟨Nat.le_trans t.1 (worth.mono w₀.x b _ h p (Std.le_refl _)),law C b t.2⟩

def Go (α:Ultra) (T:K→K→K→Nat→K→Nat→Prop) :=
  ∃β η γ:K,0<β ∧ 0<η ∧ 0<γ ∧ ∃N:Nat,∀r:Nat,N≤r→∀ε:K,0<ε→α.p (T β η γ r ε)

def Easier (T:K→K→K→Nat→K→Nat→Prop) :=
  ∀⦃β η γ β' η' γ'⦄,β≤β'→η'≤η→γ'≤γ→∀⦃r ε n⦄, T β η γ r ε n→T β' η' γ' r ε n

variable {T₁ T₂:K→K→K→Nat→K→Nat→Prop}

theorem Go.join (a:Go α T₁) (b:Go α T₂) (i:Easier T₁) (j:Easier T₂) :
    Go α (fun v w z r ε n=>T₁ v w z r ε n ∧ T₂ v w z r ε n) := by
  obtain ⟨v,w,z,o,p,q,N,t⟩:=a
  obtain ⟨v',w',z',o',p',q',N',t'⟩:=b
  obtain ⟨e,h,d₁,d₂⟩:=fit_margin w w' p p'
  obtain ⟨g,k,u₁,u₂⟩:=fit_margin z z' q q'
  refine ⟨v+v',e,g,by grind only,h,k,N+N',?_⟩
  intro r hr ε pe
  apply α.more (α.both (t r (by omega) ε pe) (t' r (by omega) ε pe))
  exact fun n p=>⟨i (by grind only) d₁ u₁ p.1,j (by grind only) d₂ u₂ p.2⟩

theorem Go.vacuous (v:α.p (fun n=>∀a b c r ε,T₁ a b c r ε n)) :
    Go α T₁ :=
  ⟨1,1,1,by grind only,by grind only,by grind only,0,
   fun r _ ε _=>α.more v (fun _ y=>y _ _ _ _ _)⟩

theorem Go.collect (l:List I)
    (T:I→K→K→K→Nat→K→Nat→Prop)
    (p:∀i∈l,Go α (T i)) (q:∀i∈l,Easier (T i)) :
    Go α (fun v w z r ε n=>∀i∈l,T i v w z r ε n) := by
  induction l with
  | nil=>exact Go.vacuous (α.all fun _ _ _ _ _ _ i h=>by simp at h)
  | cons i l ih=>
    have head:=p i List.mem_cons_self
    have rem:=ih (fun j h=>p j (List.mem_cons_of_mem i h)) (fun j h=>q j (List.mem_cons_of_mem i h))
    have tail:Easier (fun v w z r ε n=>∀i∈l,T i v w z r ε n):=by
      intro _ _ _ _ _ _ a b c _ _ _ x j t
      exact q j (List.mem_cons_of_mem i t) a b c (x j t)
    simpa only [List.forall_mem_cons] using head.join rem (q i List.mem_cons_self) tail

/-- The number of simultaneous siblings is bounded by Q times the
stamp budget. To assign one common price system it suffices to
test every individual sequence of sheets, one at a time. -/
def Individual (α:Ultra) (ws:Nat→Runway π A H Q H₀) (a:Nat→Piece V)
    (d J B:Nat) (bid:Nat→Piece V→Nat) (duty:K→Nat→Piece V→Piece V→Prop) :=
  Go α (fun β η γ r ε i=>Costing (ws i) (bid i) (fun g=>duty g i) d r J B β η γ ε (a i))

theorem combine_from (b:0<Q) (p:0<d)
    (h:Growing α ws) (e:∀n,∃c,c∈(ws n).F)
    (rule:∀γ γ':K,γ'≤γ→∀n a z,duty γ n a z→duty γ' n a z)
    (local₁:∀a:Nat→Piece V,(∀n,a n∈(ws n).F)→
      Individual α ws a d (d*(Q*budget A H)) B₀ tick₀ duty) :
    Exchange α ws d B₀ tick₀ duty := by
  let P:=List.range (Q*budget A H)
  let a (j n:Nat):=if l:j<(ws n).F.length then (ws n).F[j] else choose (e n)
  have use (j n:Nat):a j n∈(ws n).F:=by
    unfold a
    split
    · exact List.getElem_mem _
    exact choose_spec (e n)
  have cover (n:Nat) (x:0<(ws n).side) (c:Piece V) (u:c∈(ws n).F):∃j∈P,a j n=c:=by
    obtain ⟨j,l,w⟩:=List.mem_iff_getElem.mp u
    exact ⟨j,List.mem_range.mpr (Nat.lt_of_lt_of_le l ((ws n).paid.limit x)),by unfold a;rw [dif_pos l];exact w⟩
  let test j β η γ r ε n := Costing (ws n) (tick₀ n)
    (fun g=>duty g n) d r (d*(Q*budget A H)) B₀ β η γ ε (a j n)
  have step (j:Nat):Easier (test j):=by
    intro _ _ _ _ _ _ h p q _ _ n x
    exact (show Costing _ _ _ _ _ _ _ _ _ _ _ _ from x).relax (rule _ _ q n) h p
  obtain ⟨β,η,γ,o,r,u,N,l⟩:=Go.collect P test (α:=α)
    (fun j _=>local₁ _ (use j)) (fun j _=>step j)
  refine ⟨β,η,γ,o,r,u,N+d,?_⟩
  intro k hk ε pe
  apply α.more (α.both (l k (by omega) ε pe) (h 1))
  rintro n ⟨z,s,_⟩
  let take:=fun c y=>tick₀ n c≤worth B₀ β η ε (ws n).x y ∧ duty γ n c y
  have t:(ws n).F.flatMap Prod.snd≠[]:=by
    obtain ⟨i,j⟩:=e n
    obtain ⟨_,_,u,a⟩:=(ws n).paid.width _ j
    have pos:i.1≠[]:=by intro q;rw [q,List.length_nil,Nat.mul_zero] at a;omega
    obtain ⟨_,v⟩:=List.exists_mem_of_ne_nil _ pos
    obtain ⟨w,k,_⟩:=u _ v
    exact List.ne_nil_of_mem (a:=w) (List.mem_flatMap.mpr ⟨_,j,k⟩)
  obtain ⟨w,m,v⟩:= (ws n).offer take s b t p (by omega : d≤k) (fun i l=>by
    obtain ⟨j,v,rfl⟩:=cover n s i l
    exact z j v)
  refine ⟨w,v,?_,?_⟩
  · intro i _ j _ c x
    rw [m] at x
    exact (mem.mp x).2.1
  rw [m]
  exact fun _ _ _ a=>a.2

theorem combine (b:0<Q) (p:0<d)
    (h:Growing α ws) (t:∀n,(ws n).F.flatMap Prod.snd≠[])
    (rule:∀γ γ':K,γ'≤γ→∀n a z,duty γ n a z→duty γ' n a z)
    (local₁:∀a:Nat→Piece V,(∀n,a n∈(ws n).F)→
      Individual α ws a d (d*(Q*budget A H)) B₀ tick₀ duty) :
    Exchange α ws d B₀ tick₀ duty := by
  have e (n:Nat):∃i,i∈(ws n).F:= by
    apply List.exists_mem_of_ne_nil
    intro v
    exact t n (by rw [v,List.flatMap_nil])
  exact combine_from b p h e rule local₁
end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Runway.offer
#print axioms Aperture101.Burst.Meter.Go.collect
#print axioms Aperture101.Burst.Meter.combine
#print axioms Aperture101.Burst.Meter.combine_from