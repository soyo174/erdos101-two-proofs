import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section

namespace Mom101

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z}

/-- Real, essentially bounded and measurable at a specified bound. -/
structure Bdd (m : Measure Z) (C : ℝ) (f : Z → ℝ) : Prop where
  meas : AEStronglyMeasurable f m
  bd : ∀ᵐ z ∂m, ‖f z‖ ≤ C

variable {C : ℝ} {F : ℕ → Z → ℝ} {f : Z → ℝ}

theorem Bdd.pair (h : Bdd m C f) {r : Z → ℝ} (hr : Integrable r m) :
    Integrable (fun z => r z * f z) m :=
  hr.mul_bdd h.meas h.bd

theorem Bdd.norm_err (h : Bdd m C f) {r s : Z → ℝ}
    (hr : Integrable r m) (hs : Integrable s m) :
    |(∫ z, r z * f z ∂m) - ∫ z, s z * f z ∂m| ≤ (∫ z, ‖r z - s z‖ ∂m) * C := by
  rw [← integral_sub (h.pair hr) (h.pair hs), ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae ((h.pair hr).sub (h.pair hs)).abs ((hr.sub hs).norm.mul_const C) ?_)
  filter_upwards [h.bd] with z hz
  change |r z * f z - s z * f z| ≤ ‖r z - s z‖ * C
  rw [← sub_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem Bdd.integrable [IsFiniteMeasure m] (h : Bdd m C f) : Integrable f m :=
  (integrable_const C).mono' h.meas h.bd

/-- A bounded sequence tested against bounded continuous functions can be
tested against any integrable function. Also applies to restricted measures
without restricting the domain of the functions. -/
theorem weak_l1 [TopologicalSpace Z] [NormalSpace Z] [BorelSpace Z] [m.WeaklyRegular]
    (b : ∀ j, Bdd m C (F j)) (d : Bdd m C f)
    (weak : ∀ r : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, r z * F j z ∂m) atTop
      (𝓝 (∫ z, r z * f z ∂m)))
    {s : Z → ℝ} (hs : Integrable s m) :
    Tendsto (fun j => ∫ z, s z * F j z ∂m) atTop (𝓝 (∫ z, s z * f z ∂m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have p : 0 < |C| + 1 := by linarith [abs_nonneg C]
  have q : 0 < ε / 3 := by linarith
  obtain ⟨r,h,hr⟩ := hs.exists_boundedContinuous_integral_sub_le (div_pos q p)
  have e : (∫ z, ‖s z - r z‖ ∂m) * C ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (show C ≤ |C| + 1 by linarith [le_abs_self C])
       (integral_nonneg fun z => norm_nonneg (s z - r z))).trans ((le_div_iff₀ p).mp h)
  filter_upwards [Metric.tendsto_nhds.mp (weak r) _ q] with j hj
  rw [Real.dist_eq] at hj ⊢
  have a := ((b j).norm_err hs hr).trans e
  have c := (d.norm_err hs hr).trans e
  rw [abs_sub_comm] at c
  have h2 := abs_sub_le (∫ z, r z * F j z ∂m) (∫ z, r z * f z ∂m) (∫ z, s z * f z ∂m)
  exact (abs_sub_le _ (∫ z, r z * F j z ∂m) _).trans_lt (by linarith only [a,c,hj,h2])

theorem strong_of_square [IsFiniteMeasure m]
    (b : ∀ j, Bdd m C (F j)) (d : Bdd m C f)
    (weak : Tendsto (fun j => ∫ z, f z * F j z ∂m) atTop (𝓝 (∫ z, f z * f z ∂m)))
    (sq : Tendsto (fun j => ∫ z, F j z * F j z ∂m) atTop (𝓝 (∫ z, f z * f z ∂m))) :
    Tendsto (fun j => ∫ z, (F j z - f z)^2 ∂m) atTop (𝓝 0) := by
  let D := ∫ z, f z * f z ∂m
  have a := (sq.sub (weak.const_mul 2)).add_const D
  have k : D - 2 * D + D = 0 := by ring
  change Tendsto _ atTop (𝓝 (D - 2*D + D)) at a
  rw [k] at a
  refine a.congr fun j => ?_
  simp only [D, ← integral_const_mul]
  rw [← integral_sub ((b j).pair (b j).integrable)
    (((b j).pair d.integrable).const_mul 2),
    ← integral_add (Integrable.sub' ((b j).pair (b j).integrable)
      (((b j).pair d.integrable).const_mul 2)) (d.pair d.integrable)]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

end Mom101

