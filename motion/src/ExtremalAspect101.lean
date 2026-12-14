import ExtremalDual101
namespace Array101.Law
open Lean.Grind Classical Aperture101 Aperture101.Variation
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

variable {g f : E → K} {y : V → K}

def Light (t : List E) (r : Row V E) (x y : V → K) (g f : E → K) :=
  ∀ e ∈ t, ∀ i, (i = r.A e ∨ i = r.B e ∨ i = r.C e ∨ i = r.D e) →
    y i = g e * x i + f e

def visible (a : K) := 1 ≤ 2*a ∨ 2*a ≤ -1

def guess (x y : V → K) (i : V) := if visible (x i) then y i / x i else 0

theorem guessErr {i : V} (h : y i = a*x i + b) (p : visible (x i)) :
    (a - guess x y i)^2 ≤ 4*b^2 := by
  have k : 1 ≤ 4*x i ^ 2 := by
    rcases p with m|m
    · have := pmono (show (0:K) ≤ 1 by grind) m 2; grind
    · have := pmono (show (0:K) ≤ 1 by grind) (show 1 ≤ -(2*x i) by grind) 2; grind
  have eq : (a - guess x y i) * x i = - b := by
    rw [guess,if_pos p]
    have : y i / x i * x i = y i := Field.div_mul_cancel (by unfold visible at p; grind)
    grind
  have u := OrderedRing.mul_le_mul_of_nonneg_left k (show
    0 ≤ (a - guess x y i)^2 from OrderedRing.sq_nonneg)
  have v : (a - guess x y i)^2 * (x i)^2 = b^2 := by rw [←mulPow,eq]; grind
  grind

theorem guessOne {i : V} (h : y i = a*x i + b) :
    (a - guess x y i)^2 ≤ a^2 + 4*b^2 := by
  by_cases k : visible (x i)
  · have := guessErr h k
    have : 0 ≤ a^2 := OrderedRing.sq_nonneg
    grind
  · rw [guess,if_neg k]
    have : 0 ≤ b^2 := OrderedRing.sq_nonneg
    grind

theorem guessLoss (gap : Gap r t x) (l : Light t r x y g f)
    {e : E} (he : e ∈ t) :
    loss r g (guess x y) e ≤ (g e)^2 + 16*(f e)^2 := by
  obtain ⟨ab,bc,cd⟩ := gap e he e he
  have va := l _ he _ (.inl rfl)
  have vb := l _ he _ (.inr (.inl rfl))
  have vc := l _ he _ (.inr (.inr (.inl rfl)))
  have vd := l _ he _ (.inr (.inr (.inr rfl)))
  unfold loss add4
  by_cases p : visible (x (r.A e))
  · have := guessErr va p
    by_cases q : visible (x (r.B e))
    · have := guessErr vb q
      by_cases q' : visible (x (r.C e))
      · have := guessErr vc q'
        have := guessOne vd
        grind
      · have := guessErr vd (by unfold visible at *; grind)
        have := guessOne vc
        grind
    · have := guessErr vc (by unfold visible at *; grind)
      have := guessErr vd (by unfold visible at *; grind)
      have := guessOne vb
      grind
  · have := guessErr vb (by unfold visible at *; grind)
    have := guessErr vc (by unfold visible at *; grind)
    have := guessErr vd (by unfold visible at *; grind)
    have := guessOne va
    grind

theorem Peak.slope (h : Peak r s t w) (gap : Gap r t x) (l : Light t r x y g f)
    (mean : row r t w g = 0) :
    row r t w (sqr g) ≤ 48 * row r t w (sqr f) := by
  have m := h.dual mean (guess x y)
  have k := rowMono (r:=r) (x:=w) (f:=loss r g (guess x y))
    (g:=fun e => sqr g e + 16*sqr f e) (fun _ he => guessLoss gap l he)
  rw [rowAdd,rowScale] at k
  grind

theorem Peak.pivot (h : Peak r s t w) (gap : Gap r t x) (l : Light t r x y g f)
    (mean : row r t w g = 0) (z : K) :
    row r t w (sqr g) ≤ 48 * row r t w (sqr (fun e => f e + z*g e)) := by
  refine h.slope (x:=fun i => x i-z) (y:=y) ?_ ?_ mean
  · intro e he b hb; obtain ⟨u,v,w⟩ := gap e he b hb; grind
  · intro e he i hi; have := l e he i hi; grind

theorem Peak.intercept (h : Peak r s t w) (ground : Ground r s t)
    (box : ∀ i ∈ s, Box a (x i)) (l : Light t r x y g f) (mean : row r t w f = 0) :
    row r t w (sqr f) ≤ 3*a^2 * row r t w (sqr g) := by
  have m := h.dual mean y
  have k : row r t w (loss r f y) ≤ row r t w (fun e => 4*a^2*sqr g e) := by
    apply rowMono
    intro e he
    obtain ⟨u,v,w,d⟩ := ground e he
    have per (i : V) (hi : i ∈ s) (p : i = r.A e ∨ i = r.B e ∨ i = r.C e ∨ i = r.D e) :
        (f e - y i)^2 ≤ a^2 * (g e)^2 := by
      rw [l _ he i p]
      have k₀ : (x i)^2 ≤ a^2 := by
        obtain ⟨b,c⟩ := box i hi
        have := OrderedRing.mul_nonneg (show 0 ≤ a+x i by grind) (show 0 ≤ a-x i by grind)
        grind
      have := OrderedRing.mul_le_mul_of_nonneg_right k₀ (show 0 ≤ (g e)^2 from OrderedRing.sq_nonneg)
      grind
    have := per _ u (.inl rfl)
    have := per _ v (.inr (.inl rfl))
    have := per _ w (.inr (.inr (.inl rfl)))
    have := per _ d (.inr (.inr (.inr rfl)))
    unfold loss add4 sqr
    grind
  rw [rowScale] at k
  grind


def centered (r : Row V E) (t : List E) (w : V → K) (g : E → K) (e : E) :=
  g e - row r t w g / score r t w

theorem Peak.center (h : Peak r s t w) (g : E → K) :
    row r t w (centered r t w g) = 0 := by
  unfold centered
  rw [rowSub,rowConst,Field.div_mul_cancel (by have := h.bp; grind)]
  grind

theorem aspect (complete : Supremum K) (ground : Ground r s t) (ne : t ≠ [])
    (gap : Gap r t x) (l : Light t r x y g f) (box : ∀ i ∈ s, Box a (x i)) :
    ∃ w : V → K, Peak r s t w ∧
      (∀ z : K, row r t w (sqr (centered r t w g)) ≤ 48 *
        row r t w (sqr (fun e => centered r t w f e + z*centered r t w g e))) ∧
      row r t w (sqr (centered r t w f)) ≤ 3*a^2 * row r t w (sqr (centered r t w g)) := by
  obtain ⟨w,h⟩ := summit complete ground ne
  let Y := fun i => y i - row r t w g / score r t w * x i - row r t w f / score r t w
  have L : Light t r x Y (centered r t w g) (centered r t w f) := by
    intro e he i hi
    unfold Y centered
    rw [l _ he _ hi]
    grind
  exact ⟨w,h,h.pivot gap L (h.center g),h.intercept ground box L (h.center f)⟩

#print axioms aspect
#print axioms Peak.pivot
#print axioms Peak.intercept

end
end Array101.Law
