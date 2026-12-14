import MomentJoint101

/-! Identification of the spatial marginal and disintegration. Since the mass
already has a strong limit a, no Radon–Nikodým derivative is needed. -/

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Mom101
namespace Extract

variable {Z X : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
   [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
   [SecondCountableTopology Z] [SecondCountableTopology X]
   {m : Measure Z} [IsFiniteMeasure m]

omit [SecondCountableTopology Z] [SecondCountableTopology X] in
theorem mass_limit {K : ℕ → Z → Measure X} [∀ j z, IsFiniteMeasure (K j z)]
    (hk : ∀ j, Measurable (K j)) {B : ℝ} (bk : ∀ j, ∀ᵐ z ∂m, (K j z).real univ ≤ B)
    {a : ℝ≥0∞} (h : Tendsto (fun j => ∫ z, ‖(∫ x, (1 : Test X) x ∂K j z) - a.toReal‖ ∂m)
      atTop (𝓝 0)) (r : Z →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, r z * (∫ x, (1 : Test X) x ∂K j z) ∂m) atTop
      (𝓝 (∫ z, r z ∂(a • m))) := by
  have br : Bdd m ‖r‖ r := ⟨r.continuous.aestronglyMeasurable,
    Eventually.of_forall r.norm_coe_le_norm⟩
  rw [integral_smul_measure,smul_eq_mul,← integral_const_mul]
  have q := h.mul_const ‖r‖
  rw [zero_mul] at q
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [q.eventually (gt_mem_nhds he)] with j hj
  have b := br.norm_err (pick_bdd (hk j) (bk j) 1).integrable (integrable_const a.toReal)
  rw [Real.dist_eq]
  simpa only [mul_comm (r _)] using b.trans_lt hj

theorem choose_law [Nonempty X] {Q : Set Z} (cq : IsCompact Q) (hq : ∀ᵐ z ∂m, z ∈ Q)
    {K : ℕ → Z → Measure X} [∀ j z, IsFiniteMeasure (K j z)]
    (hk : ∀ j, Measurable (K j)) {B : ℝ} (bk : ∀ j, ∀ᵐ z ∂m, (K j z).real univ ≤ B)
    {a : ℝ≥0∞} (ha : a ≠ ∞) (ba : a.toReal ≤ B)
    (h : Tendsto (fun j => ∫ z, ‖(∫ x, (1 : Test X) x ∂K j z) - a.toReal‖ ∂m)
      atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ T : Z → Measure X,
      (∀ z, IsFiniteMeasure (T z)) ∧ Measurable T ∧ (∀ z, (T z).real univ ≤ B) ∧
      ∀ f : Test X, ∀ r : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, r z * (∫ x, f x ∂K (s j) z) ∂m)
        atTop (𝓝 (∫ z, r z * (∫ x, f x ∂T z) ∂m)) := by
  obtain ⟨s,hs,ρ,L⟩ := choose_joint cq hq hk bk
  let P : Measure (Z × X) := ρ
  have pm : P.fst = a • m := by
    let : IsFiniteMeasure (a • m) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact (ENNReal.mul_ne_top ha (measure_ne_top _ _)).lt_top⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro r
    rw [Measure.fst,integral_map measurable_fst.aemeasurable r.continuous.aestronglyMeasurable]
    have ok := tendsto_nhds_unique (L 1 r) ((mass_limit hk bk h r).comp hs.tendsto_atTop)
    change (∫ u, r u.1 * (1:ℝ) ∂P) = _ at ok
    simpa using ok
  let T z := a • P.condKernel z
  refine ⟨s,hs,T,?_,?_,?_,?_⟩
  · intro z
    exact ⟨by simp [T,Measure.smul_apply,ha.lt_top]⟩
  · apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [T,Measure.smul_apply,smul_eq_mul]
    exact measurable_const.mul (P.condKernel.measurable_coe hA)
  · intro z
    simpa [T,Measure.real,Measure.smul_apply] using ba
  · intro f r
    have id : (∫ u, pair r f u ∂P) = (∫ z, r z * (∫ x, f x ∂T z) ∂m) := by
      rw [← Measure.integral_condKernel ((pair r f).integrable P),pm,
        integral_smul_measure,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change a.toReal * (∫ x, r z * f x ∂P.condKernel z) =
        r z * (∫ x, f x ∂(a • P.condKernel z))
      rw [integral_const_mul,integral_smul_measure, smul_eq_mul,mul_left_comm]
    rw [← id]
    exact L f r

end Extract
end Mom101
