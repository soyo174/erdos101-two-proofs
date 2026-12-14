import TwinGuard101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
noncomputable section

variable {L Q : Type} [MetricSpace L] [MeasurableSpace L] [BorelSpace L]
    [SecondCountableTopology L] [CompactSpace L]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [SecondCountableTopology Q] [CompactSpace Q]

theorem twin_atom (κ : Measure (Twin L Q)) [IsFiniteMeasure κ] (nz : κ ≠ 0)
    (σ : Measure L) [IsFiniteMeasure σ] (K : ℝ≥0∞) (kn : K ≠ ∞)
    (fee : κ.map pair ≤ K • σ.prod σ)
    (g : Hub L Q × L → ℝ) (cg : Continuous g)
    (zero : ∀ᵐ t ∂κ, g (home t,tag t) = 0)
    (test : ∀ F : Set (Hub L Q), IsCompact F → ∀ U : Set L, IsCompact U →
      ∀ c : ℝ, 0 < c →
        κ {t | home t ∈ F ∧ tag t ∈ U} ≤ ENNReal.ofReal c * κ {t | home t ∈ F} +
          (ENNReal.ofReal c)⁻¹ * κ {t | tag t ∈ U ∧ mate t ∈ U})
    (S : Set (Hub L Q)) (full : ∀ᵐ t ∂κ, home t ∈ S) :
    ∃ h ∈ S, 0 < κ {t | g (h,tag t) = 0} := by
  let τ := κ.map tag
  let β := κ.map home
  have nz' : τ ≠ 0 := by
    intro e
    apply nz
    apply Measure.measure_univ_eq_zero.mp
    have q := congrArg (fun m : Measure L => m univ) e
    simpa [τ,Measure.map_apply tag_meas MeasurableSet.univ] using q
  by_contra! fail
  let E := {p : Hub L Q × L | g p = 0}
  have me : MeasurableSet E := measurableSet_eq_fun cg.measurable measurable_const
  have nul : β.prod τ E = 0 := by
    apply Measure.measure_prod_null_of_ae_null me
    have ht : ∀ᵐ h ∂β, τ (Prod.mk h ⁻¹' E) = 0 := by
      apply (ae_map_iff home_meas.aemeasurable
        (measurableSet_eq_fun (measurable_measure_prodMk_left me) measurable_const)).mpr
      filter_upwards [full] with t hh
      unfold τ
      rw [Measure.map_apply tag_meas (me.preimage measurable_prodMk_left)]
      exact nonpos_iff_eq_zero.mp (fail _ hh)
    exact ht
  rw [Measure.prod_apply_symm me,lintegral_eq_zero_iff (measurable_measure_prodMk_right me)] at nul
  obtain ⟨x,C,cp,xf,dense⟩ := Twins.witness τ σ nz' nul
  obtain ⟨F,cf,b,O,oo,xo,keep⟩ := Twins.tube g cg β x xf
    (ε := 1 / (K.toReal*C^2 + 1)^2) (by positivity)
  obtain ⟨U,uo,cu,up,small⟩ := dense O oo xo
  refine Twins.pinch cp (measure_ne_top _ _) (measure_ne_top _ _)
    (measure_ne_top _ _) kn up small b ?_
  intro c hp
  have top : τ U ≤ κ {t | home t ∈ F ∧ tag t ∈ U} := by
    unfold τ
    rw [Measure.map_apply tag_meas cu.measurableSet]
    apply measure_mono_ae
    filter_upwards [zero] with t he ht
    exact ⟨keep _ (uo ht) _ he,ht⟩
  have third : κ {t | tag t ∈ U ∧ mate t ∈ U} ≤ K * (σ U * σ U) := by
    have b := fee (U ×ˢ U)
    rw [Measure.map_apply pair_meas (cu.measurableSet.prod cu.measurableSet),Measure.smul_apply,
      Measure.prod_prod,smul_eq_mul] at b
    exact b
  refine top.trans ((test F cf U cu c hp).trans ?_)
  unfold β
  rw [Measure.map_apply home_meas cf.measurableSet]
  exact add_le_add (le_refl _) (mul_le_mul_right third _)
end
end Aperture101.Motion.Nimbus
