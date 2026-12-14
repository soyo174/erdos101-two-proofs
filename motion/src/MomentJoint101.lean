import MomentCompact101
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! A countable subsequence of the joint one-point measures. Only the spatial
support is assumed compact; the ambient spatial space need not be compact. -/

open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Mom101
namespace Extract

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
   {m : Measure Z} [IsFiniteMeasure m]

section Clip
variable (K : Z → Measure X) (hk : Measurable K) (B : ℝ)

def clip : Kernel Z X where
  toFun z := if (K z).real univ ≤ B then K z else 0
  measurable' := hk.ite
    (measurableSet_le (((Measure.measurable_coe MeasurableSet.univ).comp hk).ennreal_toReal)
      measurable_const) measurable_const

variable [∀ z, IsFiniteMeasure (K z)]

theorem clip_univ (z : Z) : clip K hk B z univ ≤ ENNReal.ofReal B := by
  change (if (K z).real univ ≤ B then K z else 0) univ ≤ _
  split
  · next hz => exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (measureReal_nonneg.trans hz)).mpr hz
  · simp

instance : IsFiniteKernel (clip K hk B) :=
  ⟨_,ENNReal.ofReal_lt_top,clip_univ K hk B⟩

def joint (m : Measure Z) [IsFiniteMeasure m] : FiniteMeasure (Z × X) :=
  ⟨m ⊗ₘ clip K hk B, inferInstance⟩

theorem joint_bd :
    (joint K hk B m).mass ≤ (ENNReal.ofReal B * m univ).toNNReal := by
  apply ENNReal.toNNReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  show (m ⊗ₘ clip K hk B) univ ≤ _
  rw [Measure.compProd_apply MeasurableSet.univ, ← lintegral_const]
  exact lintegral_mono fun z => clip_univ K hk B z

theorem joint_supp {Q : Set Z} (mq : MeasurableSet Q) (hq : ∀ᵐ z ∂m, z ∈ Q) :
    ∀ᵐ z ∂(joint K hk B m : Measure (Z × X)), z ∈ Q ×ˢ (univ : Set X) := by
  exact (Measure.ae_compProd_of_ae_fst (clip K hk B) mq hq).mono fun z h => ⟨h,mem_univ _⟩

end Clip

variable [MetricSpace Z] [BorelSpace Z] [MetricSpace X] [BorelSpace X] [CompactSpace X]
   [SecondCountableTopology Z] [SecondCountableTopology X]

def pair (r : Z →ᵇ ℝ) (f : Test X) : Z × X →ᵇ ℝ :=
  (r.compContinuous ⟨_,continuous_fst⟩) *
    (((ContinuousMap.equivBoundedOfCompact X ℝ) f).compContinuous ⟨_,continuous_snd⟩)

theorem joint_test {K : Z → Measure X} [∀ z, IsFiniteMeasure (K z)]
    (hk : Measurable K) {B : ℝ} (bk : ∀ᵐ z ∂m, (K z).real univ ≤ B)
    (r : Z →ᵇ ℝ) (f : Test X) :
    (∫ u, pair r f u ∂(joint K hk B m : Measure (Z × X))) =
    ∫ z, r z * (∫ x, f x ∂K z) ∂m := by
  change (∫ u, pair r f u ∂(m ⊗ₘ clip K hk B)) = _
  rw [Measure.integral_compProd ((pair r f).integrable (m ⊗ₘ clip K hk B))]
  apply integral_congr_ae
  filter_upwards [bk] with z hz
  change (∫ x, r z * f x ∂(if (K z).real univ ≤ B then K z else (0 : Measure X))) = _
  rw [if_pos hz,integral_const_mul]

theorem choose_joint {Q : Set Z} (cq : IsCompact Q) (hq : ∀ᵐ z ∂m, z ∈ Q)
    {K : ℕ → Z → Measure X} [∀ j z, IsFiniteMeasure (K j z)]
    (hk : ∀ j, Measurable (K j)) {B : ℝ} (bk : ∀ j, ∀ᵐ z ∂m, (K j z).real univ ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ ρ : FiniteMeasure (Z × X),
    ∀ f : Test X, ∀ r : Z →ᵇ ℝ,
    Tendsto (fun j => ∫ z, r z * (∫ x, f x ∂K (s j) z) ∂m)
      atTop (𝓝 (∫ u, pair r f u ∂(ρ : Measure (Z × X)))) := by
  obtain ⟨s,hs,ρ,lim⟩ := supported_pick (fun j => joint (K j) (hk j) B m)
    (ENNReal.ofReal B * m univ).toNNReal (fun j => joint_bd _ (hk j) B)
    (cq.prod isCompact_univ) (fun j => joint_supp _ (hk j) B cq.measurableSet hq)
  refine ⟨s,hs,ρ,fun f r => ?_⟩
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp lim) (pair r f)).congr
    fun j => joint_test _ (bk (s j)) r f
end Extract
end Mom101
