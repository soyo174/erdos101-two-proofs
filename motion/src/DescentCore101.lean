import Std

/-! A coefficient descent with an exceptional error per occupied tag.
No topology: only positive rescaling and a finite ramp from β to 1 are needed. -/
namespace Array101.Down
open Std Lean.Grind
variable {R W : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {β d c : R}

theorem absorb {A m v J L : R} (bp : 0 < β) (jp : 0 < J)
    (an : 0 ≤ A) (ln : 0 ≤ L) (hi : 16*L ≤ β^3*d*J)
    (few : J*m ≤ v) (pop : β^3*v ≤ 16*A) : L*m ≤ d*A := by
  have b : 0 < β^3 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos bp bp) bp
    grind
  have u := OrderedRing.mul_le_mul_of_nonneg_left few (Preorder.le_of_lt b)
  have z : β^3 * (J*m) ≤ 16*A := Std.le_trans u pop
  have v1 := OrderedRing.mul_le_mul_of_nonneg_left z ln
  have v2 := OrderedRing.mul_le_mul_of_nonneg_right hi an
  have q : 0 < β^3*J := OrderedRing.mul_pos b jp
  apply LinearOrder.le_of_not_lt
  intro e
  have v3 := OrderedRing.mul_lt_mul_of_pos_left e q
  grind

theorem contract {A e N L m : R} (bp : β ≤ c)
    (en : 0 ≤ e) (an : 0 ≤ A) (dp : 0 < d) (step : 2*d ≤ β*e)
    (sum : N < (c+d)*(1-e)*A + L*m) (credit : L*m ≤ d*A) : N ≤ c*A := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right (show β ≤ c+d by grind) en
  have t : 2*d ≤ (c+d)*e := Std.le_trans step h
  have z := OrderedRing.mul_le_mul_of_nonneg_right t an
  grind

/-- Abstract interface for hereditary admissibility with an optimizer.
The last field is only for very large, dense optimal instances. -/
structure Model (W R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (β e : R) where
  count : W → R
  area : W → R
  good : W → Prop
  optimal : W → Prop
  nonneg : ∀ E, good E → 0 ≤ area E
  base : ∀ E, good E → count E ≤ area E
  select : ∀ E, good E → ∃ F, good F ∧ optimal F ∧ area F ≤ area E ∧
    count E - β*area E ≤ count F - β*area F
  focus : ∀ J : R, 0 < J → ∃ T : R, 0 ≤ T ∧
    ∀ F, good F → optimal F → T < count F → β*area F ≤ count F →
    ∃ m v : R, J*m ≤ v ∧ β^3*v ≤ 16*area F ∧
    ∀ B L : R, 0 < B → 0 ≤ L → (∀ E, good E → count E ≤ B*area E + L) →
    count F < B*(1-e)*area F + L*m

namespace Model
variable {e : R} (P : Model W R β e)
def Bound (c : R) : Prop :=
  ∃ L : R, 0 ≤ L ∧ ∀ E, P.good E → P.count E ≤ c*P.area E + L

theorem improve (bp : 0 < β) (bc : β ≤ c) (en : 0 ≤ e) (dp : 0 < d)
    (step : 2*d ≤ β*e) (scale : ∀ L : R, 0 ≤ L → ∃ J : R, 0 < J ∧ 16*L ≤ β^3*d*J)
    (prior : P.Bound (c+d)) : P.Bound c := by
  obtain ⟨L,ln,upper⟩ := prior
  obtain ⟨J,jp,hi⟩ := scale L ln
  obtain ⟨T,tn,run⟩ := P.focus J jp
  refine ⟨T,tn,?_⟩
  intro E good
  obtain ⟨F,good',opt,mono,loss⟩ := P.select E good
  have an := P.nonneg F good'
  have mon := OrderedRing.mul_le_mul_of_nonneg_left mono (show 0 ≤ c-β by grind)
  suffices h : P.count F ≤ c*P.area F + T by grind
  by_cases small : P.count F ≤ T
  · have := OrderedRing.mul_nonneg (show 0 ≤ c by grind) an
    grind
  by_cases sparse : P.count F ≤ β*P.area F
  · have := OrderedRing.mul_le_mul_of_nonneg_right bc an
    grind
  obtain ⟨m,v,few,pop,cost⟩ := run F good' opt (by grind) (by grind)
  have credit := absorb bp jp an ln hi few pop
  have strict := cost (c+d) L (by grind) ln upper
  have := contract bc en an dp step strict credit
  grind

theorem descend (bp : 0 < β) (en : 0 ≤ e) (dp : 0 < d) (step : 2*d ≤ β*e)
    (scale : ∀ L : R, 0 ≤ L → ∃ J : R, 0 < J ∧ 16*L ≤ β^3*d*J)
    (ramp : Nat → R) (first : ramp 0 = β) (next : ∀ n, ramp (n+1) = ramp n + d)
    (top : ∃ n, 1 ≤ ramp n) : P.Bound β := by
  have above (n : Nat) : β ≤ ramp n := by
    induction n with
    | zero => rw [first]; exact Std.le_refl _
    | succ n ih => rw [next]; grind
  have strip (n : Nat) : P.Bound (ramp n) → P.Bound β := by
    induction n with
    | zero => rw [first]; exact id
    | succ n ih =>
      rw [next]
      exact fun u => ih (P.improve bp (above n) en dp step scale u)
  obtain ⟨n,big⟩ := top
  apply strip n
  refine ⟨0,Std.le_refl _,?_⟩
  intro E good
  have := OrderedRing.mul_le_mul_of_nonneg_right big (P.nonneg _ good)
  have := P.base E good
  grind

end Model
end Array101.Down
#print axioms Array101.Down.absorb
#print axioms Array101.Down.contract
#print axioms Array101.Down.Model.improve
#print axioms Array101.Down.Model.descend
