import ApertureNimbusFilter101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
variable {V' L' : Type} [MeasurableSpace L] [MeasurableSpace L']

def pile (s : List V) (f : V → L) : Measure L :=
  (s.map (fun i => Measure.dirac (f i))).sum

@[simp] theorem pile_nil (f : V → L) : pile [] f = 0 := rfl

theorem pile_append (s t : List V) (f : V → L) :
    pile (s ++ t) f = pile s f + pile t f := by simp [pile]

theorem pile_cons (v : V) (s : List V) (f : V → L) :
    pile (v :: s) f = Measure.dirac (f v) + pile s f := by simp [pile]

theorem pile_apply (s : List V) (f : V → L) {E : Set L} (h : MeasurableSet E) :
    pile s f E = count s (fun i => f i ∈ E) := by
  classical
  induction s with
  | nil => simp [count]
  | cons v s ih =>
    rw [pile_cons, Measure.add_apply, Measure.dirac_apply' _ h, ih]
    by_cases hv : f v ∈ E <;> simp [count, hv, add_comm]

@[simp] theorem pile_mass (s : List V) (f : V → L) :
    pile s f univ = s.length := by simp [pile_apply _ _ MeasurableSet.univ, count]

instance (s : List V) (f : V → L) : IsFiniteMeasure (pile s f) :=
  ⟨by simp⟩

def empirical [Nonempty L] (s : List V) (f : V → L) : ProbabilityMeasure L :=
  if h : 0 < s.length then
    ⟨(s.length : ℝ≥0∞)⁻¹ • pile s f, ⟨by
      rw [Measure.smul_apply, pile_mass, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_self (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _)⟩⟩
  else
    ⟨Measure.dirac (Classical.arbitrary L), inferInstance⟩

theorem empirical_measure [Nonempty L] {s : List V} (p : 0 < s.length) (f : V → L) :
    (empirical s f : Measure L) = (s.length : ℝ≥0∞)⁻¹ • pile s f := by
  simp [empirical, p]

theorem empirical_apply [Nonempty L] {s : List V} (p : 0 < s.length) (f : V → L)
    {E : Set L} (h : MeasurableSet E) :
    (empirical s f : Measure L) E =
      (count s (fun i => f i ∈ E) : ℝ≥0∞) / s.length := by
  rw [empirical_measure p, Measure.smul_apply, pile_apply _ _ h, smul_eq_mul,
    ENNReal.div_eq_inv_mul]

theorem empirical_map [Nonempty L] [Nonempty L'] {s : List V} (p : 0 < s.length)
    (f : V → L) {g : L → L'} (h : Measurable g) :
    (empirical s f).map h.aemeasurable = empirical s (g ∘ f) := by
  apply Subtype.ext
  change ((empirical s f).map h.aemeasurable : Measure L') = _
  rw [ProbabilityMeasure.toMeasure_map]
  ext E b
  change Measure.map g (empirical s f : Measure L) E = (empirical s (g ∘ f) : Measure L') E
  rw [Measure.map_apply h b, empirical_apply p _ (h b), empirical_apply p _ b]
  rfl

theorem pile_product (s : List V) (t : List V') (f : V → L) (g : V' → L') :
    (pile s f).prod (pile t g) = pile (s ×ˢ t) (fun p => (f p.1, g p.2)) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [pile_cons, Measure.add_prod, ih, List.product_cons, pile_append]
    congr 1
    ext E b
    have z : Measurable (Prod.mk (f a) : L' → L × L') := measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_apply z b, pile_apply _ _ (z b), pile_apply _ _ b]
    simp [count, List.filter_map, Function.comp_def]
    rfl

theorem empirical_product [Nonempty L] [Nonempty L'] {s : List V} {t : List V'}
    (p : 0 < s.length) (q : 0 < t.length) (f : V → L) (g : V' → L') :
    (empirical s f : Measure L).prod (empirical t g : Measure L') =
      (empirical (s ×ˢ t) (fun p => (f p.1, g p.2)) : Measure (L × L')) := by
  have pq : 0 < (s ×ˢ t).length := by rw [List.length_product]; exact Nat.mul_pos p q
  rw [empirical_measure p, empirical_measure q, empirical_measure pq, Measure.prod_smul_left,
    Measure.prod_smul_right, pile_product, smul_smul, List.length_product, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by exact_mod_cast p.ne')) (Or.inl (ENNReal.natCast_ne_top _))]

end
end Aperture101.Motion.Nimbus
