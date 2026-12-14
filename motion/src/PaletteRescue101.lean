import PaletteReceipt101
namespace Aperture101.Burst.Meter
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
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

theorem aggregate {α:Type} (u:List α) (f g:α→Nat) :
    mass u (fun a=>f a+g a)=mass u f+mass u g := by
  induction u with
  | nil=>simp [mass_nil]
  | cons a u ih=>rw [mass_cons,mass_cons,mass_cons,ih]; omega

def picked (piles:Point→List (Piece V)) (event:Piece V→Prop) (p:Point) :=
  ((part (piles p) event).flatMap Prod.snd).length

theorem picked_sum (grid:List Point) (piles:Point→List (Piece V)) (event:Piece V→Prop) :
    mass grid (picked piles event) = ((gathered grid piles event).flatMap Prod.snd).length := by
  induction grid with
  | nil=>simp [mass_nil,gathered]
  | cons p rest ih=>
    rw [mass_cons,ih]
    simp only [gathered,List.flatMap_cons,List.flatMap_append,List.length_append,picked]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.spend_picked (g:Districts s P c x y Z A H d k' r piles)
    (event:Piece V→Prop) (grid:List Point) (z:grid.Nodup) :
    mass grid (picked piles event) ≤ (stock P c piles event).length := by
  rw [picked_sum]
  apply (g.compiled event grid z).length_le_of_subset
  intro e m
  obtain ⟨a,v,u⟩:=List.mem_flatMap.mp m
  obtain ⟨p,_,i,j⟩:=gathered_mem.mp v
  obtain ⟨eP,cp⟩:=mem.mp (((g.cut p).guests _ i).2.subset u)
  exact mem.mpr ⟨eP,a,cp.symm ▸ i,u,j⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.picked_cap (g:Districts s P c x y Z A H d k' r piles)
    (event:Piece V→Prop) (p:Point) :
    picked piles event p ≤ (budget A H*r)*(budget A H*r) := by
  apply Nat.le_trans ((occupancy _ _ _).length_le)
  have bound (F:List (Piece V)) (a:∀i∈F,Raw i.1 i.2 x y Z (A:K)) :
      (F.flatMap Prod.snd).length ≤
      (F.flatMap Prod.fst).length*(F.flatMap Prod.fst).length := by
    induction F with
    | nil=>simp
    | cons j l ih=>
      have z := (Array101.Hol.Physical.sides (a _ (List.mem_cons_self)).gr).2.2
      rw [Nat.pow_two] at z
      have k := ih (fun _ h=>a _ (List.mem_cons.mpr (.inr h)))
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
        Nat.add_mul,Nat.mul_add,Nat.mul_add]
      omega
  have aux := bound _ (fun _ m=>((g.cut p).clean _ m).1)
  have h := Nat.le_trans (g.cut p).cap.2.1 (g.bound p)
  exact Nat.le_trans aux (Nat.mul_self_le_mul_self h)

theorem tiny_piece (l u v r:Nat) (h:u≤v*v) (z:l*l*u≤r*r) : l*u≤r*v := by
  rw [←Nat.mul_self_le_mul_self_iff,
      show l*u*(l*u)=l*l*u*u by ac_rfl,
      show r*v*(r*v)=r*r*(v*v) by ac_rfl]
  exact Nat.mul_le_mul z h

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem narrow_loss {take :Piece V→Prop}
    (q:∀a∈F,Raw a.1 a.2 x y Z (A:K))
    (lost:∀a∈F,event a → ρ*ρ*a.2.length ≥ r*r → take a) :
    ρ*((part F event).flatMap Prod.snd).length ≤
    ρ*((part F take).flatMap Prod.snd).length+r*(F.flatMap Prod.fst).length := by
  induction F with
  | nil=>simp [part]
  | cons a l ih=>
    have v (b:Piece V) (p:b∈l) : b∈a::l := List.mem_cons.mpr (Or.inr p)
    have j := ih (fun _ m=>q _ (v _ m)) (fun _ m=>lost _ (v _ m))
    have single : ρ*(if event a then a.2.length else 0) ≤
        ρ*(if take a then a.2.length else 0)+r*a.1.length := by
      by_cases act:event a
      · rw [if_pos act]
        by_cases good:take a
        · simp [good]
        rw [if_neg good,Nat.mul_zero,Nat.zero_add]
        have cap := (Array101.Hol.Physical.sides (q a List.mem_cons_self).gr).2.2
        rw [Nat.pow_two] at cap
        exact tiny_piece _ _ _ _ cap (Nat.le_of_lt (Nat.not_le.mp
          (fun h=>good (lost _ List.mem_cons_self act h))))
      simp [act]
    have row (g:Piece V→Prop) : ((part (a::l) g).flatMap Prod.snd).length =
        (if g a then a.2.length else 0) + ((part l g).flatMap Prod.snd).length := by
      by_cases k:g a <;> simp [part,k]
    rw [row,row,List.flatMap_cons,List.length_append,Nat.mul_add,Nat.mul_add,Nat.mul_add r]
    omega

def debt (score:Point→Nat) (W:Nat) (p:Point) := W-score p

/- The stake is lost only at low-scoring cells or in children of order
below r/ρ. A low cell is paid for only once, even with many parents. -/
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.local_bill (g:Districts s P c x y Z A H d k' r piles)
    (p:Point) (score:Point→Nat) {take:Piece V→Prop}
    (keep:debt score W p<Λ → ∀a∈piles p,event a → r*r ≤ ρ*ρ*a.2.length → take a) :
    Λ*ρ*picked piles event p ≤ Λ*ρ*picked piles take p +
      Λ*(r*(budget A H*r)) + ρ*((budget A H*r)*(budget A H*r))*debt score W p := by
  by_cases h:debt score W p<Λ
  · have b := narrow_loss (fun _ l=>((g.cut p).clean _ l).1) (keep h)
    have u := Nat.le_trans (g.cut p).cap.2.1 (g.bound p)
    have v := Nat.mul_le_mul_left Λ (Nat.le_trans b
      (Nat.add_le_add_left (Nat.mul_le_mul_left r u) _))
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at v
    exact Nat.le_trans v (Nat.le_add_right _ _)
  have bound := Nat.mul_le_mul (Nat.not_lt.mp h)
    (Nat.mul_le_mul_left ρ (g.picked_cap event p))
  rw [←Nat.mul_assoc,Nat.mul_comm (debt score W p)] at bound
  exact Nat.le_trans bound (Nat.le_add_left _ _)

theorem grid_cost (grid:List Point) (event take:Piece V→Prop) (piles:Point→List (Piece V))
    (score:Point→Nat)
    (bill:∀p∈grid,Λ*ρ*picked piles event p ≤ Λ*ρ*picked piles take p +
      Λ*(r*(u*r)) + ρ*((u*r)*(u*r))*debt score W p) :
    Λ*ρ*mass grid (picked piles event) ≤ Λ*ρ*mass grid (picked piles take) +
      grid.length*(Λ*(r*(u*r))) + ρ*((u*r)*(u*r))*mass grid (debt score W) := by
  have v := mass_mono bill
  rw [aggregate grid (fun p=>Λ*ρ*picked piles take p + Λ*(r*(u*r))),
      aggregate,mass_const grid (Λ*(r*(u*r))),factoring,factoring,factoring] at v
  exact v

theorem balance_grid (s m t x y a b:Nat) (pa:0<a) (enough:s≤b*m)
    (bound:a*m ≤ a*t+x+y)
    (u:4*b*x≤a*s) (w:4*b*y≤a*s) : s≤2*b*t := by
  have q := Nat.mul_le_mul_left (4*a) enough
  have z := Nat.mul_le_mul_left (4*b) bound
  rw [Nat.mul_add,Nat.mul_add] at z
  apply Nat.le_of_mul_le_mul_left (c:=a) _ pa
  rw [show 4*a*(b*m) = 4*b*(a*m) by ac_rfl] at q
  rw [show 4*b*(a*t)=2*(a*(2*b*t)) by ac_rfl] at z
  rw [show 4*a*s=4*(a*s) by ac_rfl] at q
  omega

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Districts.salvage (g:Districts s P c x y Z A H d k' r piles)
    (score:Point→Nat) (clean:grid.Nodup)
    (p:0<Λ) (q:0<ρ)
    (big:S.length*S.length ≤ B₀*mass grid (picked piles event))
    (thin:4*B₀*(grid.length*(Λ*(r*(budget A H*r)))) ≤ Λ*ρ*(S.length*S.length))
    (rare:4*B₀*(ρ*((budget A H*r)*(budget A H*r))*mass grid (debt score W))
      ≤ Λ*ρ*(S.length*S.length))
    (sd:ρ*ρ≤D) (bd:2*B₀≤D)
    (keep:∀p∈grid,debt score W p<Λ →
        ∀a∈piles p,event a → r*r ≤ ρ*ρ*a.2.length →
        Full a.2 x y Z ∧ Echoes S P a.1 a.2 x) :
    S.length*S.length ≤ D*(stock P c piles (qualifying S P x y Z r D)).length := by
  let take := qualifying S P x y Z r D
  have bill := grid_cost grid event take piles score (W:=W) (Λ:=Λ) (ρ:=ρ)
    (u:=budget A H) (r:=r) (fun i m=>g.local_bill _ score (fun a b h y e=>
      ⟨Nat.le_trans e (Nat.mul_le_mul_right _ sd),keep _ m a b h y e⟩))
  have j := balance_grid _ _ _ _ _ _ _ (Nat.mul_pos p q) big bill thin rare
  exact Nat.le_trans j (Nat.mul_le_mul bd (g.spend_picked _ _ clean))

theorem debt_identity (grid:List Point) (score:Point→Nat) (ceiling:∀p∈grid,score p≤W) :
    mass grid score + mass grid (debt score W) = grid.length*W := by
  rw [←aggregate, ←mass_const]
  apply Nat.le_antisymm <;> apply mass_mono <;>
    intro i h <;> have a := ceiling i h <;> unfold debt <;> omega

def Witness (s S:List V) (t P:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (A H d r D:Nat) : Prop :=
  ∃k':Nat,∃piles:Point→List (Piece V),
    Districts s P (zone s t x y Z r) x y Z A H d k' r piles ∧
    S.length*S.length ≤ D*(stock P (zone s t x y Z r) piles (qualifying S P x y Z r D)).length

/-- Scores may include all the parents, not just this one. Each score
and both comparison cutoffs can be chosen after fixing the true input.
The selector does not require the other parents to be saturated. -/
structure Boom (s S:List V) (t P:List (Quad V)) (x y:V→K) (Z:Quad V→K×K)
    (A H d r D k':Nat) (piles:Point→List (Piece V)) (grid:List Point)
    (score:Point→Nat) (event:Piece V→Prop) (W gap fee throttle price:Nat) : Prop where
  cut : Districts s P (zone s t x y Z r) x y Z A H d k' r piles
  clean : grid.Nodup
  positive : 0<gap ∧ 0<throttle
  average : grid.length*W ≤ mass grid score + grid.length*fee
  ceiling : ∀p∈grid,score p ≤ W
  big : S.length*S.length ≤ price*mass grid (picked piles event)
  thin : 4*price*(grid.length*(r*(budget A H*r))) ≤ throttle*(S.length*S.length)
  rare : 4*price*(((budget A H*r)*(budget A H*r))*(grid.length*fee)) ≤ gap*(S.length*S.length)
  budgeted : throttle*throttle≤D ∧ 2*price≤D
  stable : ∀p∈grid,debt score W p<gap →
        ∀a∈piles p,event a → r*r ≤ throttle*throttle*a.2.length →
        Full a.2 x y Z ∧ Echoes S P a.1 a.2 x

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Boom.witness {gap fee throttle price:Nat} {score:Point→Nat}
    (q:Boom s S t P x y Z A H d r D k' piles grid score event W gap fee throttle price) :
    Witness s S t P x y Z A H d r D := by
  have h := debt_identity _ _ q.ceiling
  have j := q.average
  have b : mass grid (debt score W)≤grid.length*fee := by omega
  refine ⟨k',piles,q.cut,q.cut.salvage score q.clean q.positive.1 q.positive.2 q.big
    ?_ ?_ q.budgeted.1 q.budgeted.2 q.stable⟩
  · have n := Nat.mul_le_mul_left gap q.thin
    rw [show 4 * price * (grid.length * (gap * (r * (budget A H * r)))) =
        gap*(4*price*(grid.length*(r*(budget A H*r)))) by ac_rfl, Nat.mul_assoc gap throttle]
    exact n
  · have n := Nat.mul_le_mul_left throttle q.rare
    rw [show 4*price*(throttle*((budget A H*r)*(budget A H*r))*mass grid (debt score W)) =
      throttle*(4*price*(((budget A H*r)*(budget A H*r))*mass grid (debt score W))) by ac_rfl,
      show gap*throttle*(S.length*S.length) = throttle*(gap*(S.length*S.length)) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))) n

end
end Aperture101.Burst.Meter

#print axioms Aperture101.Burst.Meter.Districts.salvage
#print axioms Aperture101.Burst.Meter.Boom.witness
