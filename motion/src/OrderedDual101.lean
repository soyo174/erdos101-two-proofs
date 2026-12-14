import ExtremalBase101
namespace Array101.Ordered
open Lean.Grind Classical Aperture101 Aperture101.Variation Array101.Law
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {l : List I} {a b c P Q w f : I → K}
  {p q z t ε α β u v : K}


theorem sqnn (a : K) : 0 ≤ a^2 := by
  by_cases h : 0 ≤ a
  · exact pnn h _
  have := pnn (show 0 ≤ -a by grind) 2
  grind

theorem afloor (hp : 0 ≤ p) (hq : 0 ≤ q) (sq : z^2 ≤ p*q) : 2*z ≤ p+q := by
  by_cases gg : p+q < 2*z
  · have h := OrderedRing.mul_pos
      (show 0 < 2*z-(p+q) by grind) (show 0 < 2*z+(p+q) by grind)
    have := sqnn (p-q)
    grind
  · grind

theorem gapDual (hp : 0 ≤ p) (hq : 0 ≤ q) (sq : z^2 ≤ p*q)
    (tlo : -1 ≤ t) (thi : t ≤ 1) :
    (2*ε)*(z*t-p*t) ≤ ε^2*p+(p+q-2*z) := by
  by_cases pp : 0 < p
  · apply mulDrop pp
    by_cases h : 0 ≤ (2*ε)*(z-p)
    · have g := OrderedRing.mul_le_mul_of_nonneg_left thi h
      have s := sqnn (ε*p-z+p)
      have := OrderedRing.mul_le_mul_of_nonneg_left g hp
      grind
    · have g := OrderedRing.mul_le_mul_of_nonneg_left tlo
        (show 0 ≤ -(2*ε)*(z-p) by grind)
      have s := sqnn (ε*p+z-p)
      have := OrderedRing.mul_le_mul_of_nonneg_left g hp
      grind
  have e : p = 0 := by grind
  subst p
  by_cases n : z = 0
  · subst z; grind
  have := sqpos n
  grind

/-- One pair of complementary masses. The one-sided bound fits
sign products and also their negatives. -/
structure Lawful (l : List I) (w P Q f : I → K) : Prop where
  point : ∀ i ∈ l, 0 ≤ P i ∧ 0 ≤ Q i ∧ (w i)^2 ≤ P i * Q i ∧ -1 ≤ f i ∧ f i ≤ 1
  cap : tot l P ≤ 1
  dual : tot l Q ≤ 1
  pairs : tot l (fun i => P i * f i) ≤ 1 - tot l P

theorem Lawful.bound (h : Lawful l w P Q f) (pos : 0 < ε) (small : ε ≤ 1)
    (near : 2-ε^2 ≤ 2*tot l w) : tot l (fun i => w i * f i) ≤ 2*ε := by
  have sum : tot l (fun i => 2*w i) ≤ tot l (fun i => P i + Q i) := by
    apply mono
    intro i hi
    obtain ⟨a,b,c,_⟩ := h.point i hi
    exact afloor a b c
  rw [distribute,plus] at sum
  have tp := h.cap
  have tq := h.dual
  have pm : 1-tot l P ≤ ε := by
    have := OrderedRing.mul_le_mul_of_nonneg_left small (show 0 ≤ ε by grind)
    grind
  have sum' : tot l (fun i => (2*ε)*(w i*f i - P i*f i)) ≤
      tot l (fun i => ε^2*P i + ((P i+Q i)-2*w i)) := by
    apply mono
    intro i hi
    obtain ⟨a,b,c,d,e⟩ := h.point i hi
    exact gapDual a b c d e
  rw [distribute,minus,plus,distribute,minus,plus,distribute] at sum'
  have t1 := OrderedRing.mul_le_mul_of_nonneg_left tp (sqnn ε)
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans h.pairs pm)
    (show 0 ≤ 2*ε by grind)
  apply mulDrop (show 0 < 2*ε by grind)
  grind

end
end Array101.Ordered
#print axioms Array101.Ordered.Lawful.bound