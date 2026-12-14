import PaletteEqual101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
variable {L Q : Type}
  [MetricSpace L] [MeasurableSpace L] [BorelSpace L]
  [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]


variable [SecondCountableTopology L]

/-- Test the same scalar Jensen inequality after restricting the hub
to an arbitrary measured region of the rank plane. The estimate
therefore holds on almost every fibre as well. -/
theorem jensen_kernel
    (Z:Hub L Q→Plane) (mz:Measurable Z)
    (μ:Measure (Twin L Q)) (κ:Kernel Plane (Twin L Q)) [IsFiniteKernel κ]
    (raw:volume ⊗ₘ κ = μ.map (fun t=>(Z (home t),t)))
    (h:∀ (F:Set (Hub L Q)),MeasurableSet F→∀(U:Set L),IsCompact U→∀c:ℝ,0<c→
      μ {t|home t∈F ∧ tag t∈U} ≤ ENNReal.ofReal c * μ {t|home t∈F} +
        (ENNReal.ofReal c)⁻¹ * μ {t|home t∈F ∧ tag t∈U ∧ mate t∈U}) :
    ∀ (F:Set (Hub L Q)),IsCompact F→∀(U:Set L),IsCompact U→∀c:ℝ,0<c→
      ∀ᵐ z∂volume,κ z {t|home t∈F ∧ tag t∈U} ≤ ENNReal.ofReal c * κ z {t|home t∈F} +
        (ENNReal.ofReal c)⁻¹ * κ z {t|tag t∈U ∧ mate t∈U} := by
  intro F cf U cu c cp
  have mf:=cf.measurableSet
  have mu:=cu.measurableSet
  have mq:Measurable (fun t:Twin L Q=>(Z (home t),t)) :=
    (mz.comp home_meas).prodMk measurable_id'
  have hb:MeasurableSet {t:Twin L Q|home t∈F}:=home_meas mf
  have hy:MeasurableSet {t:Twin L Q|tag t∈U ∧ mate t∈U}:=(tag_meas mu).inter (mate_meas mu)
  have ha:MeasurableSet {t:Twin L Q|home t∈F ∧ tag t∈U}:=hb.inter (tag_meas mu)
  have qa:=κ.measurable_coe ha
  have qb:=κ.measurable_coe hb
  have qy:=κ.measurable_coe hy
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite qa ?_
  intro S hs _
  rw [lintegral_add_left (show Measurable (fun z=>ENNReal.ofReal c * κ z {t|home t∈F}) from measurable_const.mul qb),lintegral_const_mul _ qb,
    lintegral_const_mul _ qy,←Measure.compProd_apply_prod hs ha,←Measure.compProd_apply_prod hs hb,
    ←Measure.compProd_apply_prod hs hy,raw,Measure.map_apply mq (hs.prod ha),
    Measure.map_apply mq (hs.prod hb),Measure.map_apply mq (hs.prod hy)]
  have v:=h (Z ⁻¹' S ∩ F) ((mz hs).inter mf) U cu c cp
  have left:
      (fun t:Twin L Q=>(Z (home t),t)) ⁻¹' (S ×ˢ {t|home t∈F ∧ tag t∈U}) =
        {t|home t∈Z ⁻¹' S ∩ F ∧ tag t∈U} := by
    ext t
    exact and_assoc.symm
  rw [left]
  refine v.trans (add_le_add le_rfl (mul_le_mul_right (measure_mono ?_) _))
  intro t ht
  exact ⟨ht.1.1,ht.2⟩
end
end Aperture101.Motion.Nimbus

#print axioms Aperture101.Motion.Nimbus.jensen_kernel