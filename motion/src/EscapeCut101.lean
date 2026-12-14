import EscapeOutside101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

  {x : Y → ℝ} {β : Measure Y} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} 
variable {X : Type} [MeasurableSpace X] {η : Measure X} {u : X → Pt} {v : X → Y}
    {H : Set (Pt × Y)} {κ : Kernel Pt Y} [IsFiniteKernel κ]

/-- Restrict a disintegration to a moving Borel event, without renormalizing. -/
def cut (κ : Kernel Pt Y) [IsFiniteKernel κ] (mh : MeasurableSet H) : Kernel Pt Y where
  toFun z := (κ z).restrict (Prod.mk z ⁻¹' H)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S ms => ?_
    simp_rw [Measure.restrict_apply ms]
    exact Kernel.measurable_kernel_prodMk_left
      ((ms.preimage measurable_snd).inter mh)

omit [MetricSpace Y] [BorelSpace Y] in
instance cut_finite (mh : MeasurableSet H) : IsFiniteKernel (cut κ mh) :=
  isFiniteKernel_of_le (ν := κ) (fun _ _ => Measure.restrict_le_self _)

omit [MetricSpace Y] [BorelSpace Y] in
lemma cut_apply (mh : MeasurableSet H) (z : Pt) :
    cut κ mh z = (κ z).restrict (Prod.mk z ⁻¹' H) := rfl

omit [MetricSpace Y] [BorelSpace Y] in
lemma cut_raw (mh : MeasurableSet H) (mu : Measurable u) (mv : Measurable v)
    (raw : volume ⊗ₘ κ = η.map (fun i => (u i,v i))) :
    volume ⊗ₘ cut κ mh =
      (η.restrict ((fun i => (u i,v i)) ⁻¹' H)).map (fun i => (u i,v i)) := by
  rw [←Measure.restrict_map (mu.prodMk mv) mh,←raw]
  ext S ms
  rw [Measure.restrict_apply ms,Measure.compProd_apply ms,Measure.compProd_apply (ms.inter mh)]
  exact lintegral_congr fun z => Measure.restrict_apply (ms.preimage measurable_prodMk_left)

omit [MetricSpace Y] [BorelSpace Y] in
lemma sampled (mu : Measurable u) (mv : Measurable v)
    (raw : volume ⊗ₘ κ = η.map (fun i => (u i,v i))) :
    ∀ᵐ z ∂η.map u, κ z ≠ 0 := by
  let S := {z : Pt | κ z Set.univ = 0}
  have ms : MeasurableSet S := measurableSet_eq_fun (κ.measurable_coe MeasurableSet.univ)
    measurable_const
  have zs : η.map u S = 0 := by
    have e : η.map u S = (volume ⊗ₘ κ) (S ×ˢ Set.univ) := by
      rw [raw,Measure.map_apply (mu.prodMk mv) (ms.prod .univ),Measure.map_apply mu ms]
      congr 1; ext; simp
    rw [e,Measure.compProd_apply_prod ms MeasurableSet.univ]
    apply (lintegral_eq_zero_iff (κ.measurable_coe MeasurableSet.univ)).mpr
    filter_upwards [ae_restrict_mem ms] with z hz
    exact hz
  simpa [ae_iff,S] using zs

end Mom101.Escape.Jet
