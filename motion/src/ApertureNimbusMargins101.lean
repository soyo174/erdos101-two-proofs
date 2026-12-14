import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
namespace Aperture101.Motion.Nimbus
variable {Y : Type} [MeasurableSpace Y] {η : Measure (Y × Y)} {σ β : Measure Y}
  [SFinite σ] [SFinite β]

/-- Recover a reference product solely from its control of the two marginals.
The larger product control need not have any relation to that reference measure. -/
theorem pair_ac (h : η ≪ σ.prod σ) (a : η.map Prod.fst ≪ β) (b : η.map Prod.snd ≪ β) :
    η ≪ β.prod β := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro E me null
  let G := {x | β (Prod.mk x ⁻¹' E) = 0}
  have g : MeasurableSet G := measurableSet_eq_fun (measurable_measure_prodMk_left me) measurable_const
  have ag : ∀ᵐ p ∂η, p.1 ∈ G := ae_of_ae_map measurable_fst.aemeasurable
    (a.ae_le (show ∀ᵐ x ∂β, x ∈ G from Measure.measure_ae_null_of_prod_null null))
  let F := E ∩ Prod.fst ⁻¹' G
  have mf : MeasurableSet F := me.inter (measurable_fst g)
  have z : (σ.prod β) F = 0 := by
    apply Measure.measure_prod_null_of_ae_null mf
    apply ae_of_all
    intro x
    by_cases xg : x ∈ G
    · exact measure_mono_null (fun _ m => m.1) (show β (Prod.mk x ⁻¹' E) = 0 from xg)
    · have w : Prod.mk x ⁻¹' F = ∅ := eq_empty_of_forall_notMem (fun _ m => xg m.2)
      change β _ = 0
      rw [w,measure_empty]
  let T := {y | σ ((fun x => (x,y)) ⁻¹' F) = 0}
  have mt : MeasurableSet T := measurableSet_eq_fun (measurable_measure_prodMk_right mf) measurable_const
  have bt : ∀ᵐ y ∂β, y ∈ T := by
    rw [Measure.prod_apply_symm mf, lintegral_eq_zero_iff (measurable_measure_prodMk_right mf)] at z
    exact z
  have at' : ∀ᵐ p ∂η, p.2 ∈ T := ae_of_ae_map measurable_snd.aemeasurable (b.ae_le bt)
  have y : (σ.prod σ) (F ∩ Prod.snd ⁻¹' T) = 0 := by
    have mz := mf.inter (measurable_snd mt)
    rw [Measure.prod_apply_symm mz, lintegral_eq_zero_iff (measurable_measure_prodMk_right mz)]
    apply ae_of_all
    intro v
    by_cases vt : v ∈ T
    · exact measure_mono_null (fun _ m => m.1) (show σ ((fun x => (x,v)) ⁻¹' F) = 0 from vt)
    · have w : (fun x => (x,v)) ⁻¹' (F ∩ Prod.snd ⁻¹' T) = ∅ :=
        eq_empty_of_forall_notMem (fun _ m => vt m.2)
      change σ _ = 0
      rw [w,measure_empty]
  have ae : E =ᵐ[η] (F ∩ Prod.snd ⁻¹' T : Set (Y × Y)) := by
    filter_upwards [ag, at'] with p g' t'
    exact propext ⟨fun e => ⟨⟨e,g'⟩,t'⟩,fun e => e.1.1⟩
  exact (measure_congr ae).trans (h y)

theorem quartet_ac {row : Measure (Fin 4 → Y)} {i j : Fin 4}
    (h : row.map (fun a => (a i,a j)) ≪ σ.prod σ)
    (a : row.map (fun w => w i) ≪ β) (b : row.map (fun w => w j) ≪ β) :
    row.map (fun w => (w i,w j)) ≪ β.prod β := by
  have m : Measurable (fun w : Fin 4 → Y => (w i,w j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  apply pair_ac h
  · rw [Measure.map_map measurable_fst m]
    exact a
  rw [Measure.map_map measurable_snd m]
  exact b
end Aperture101.Motion.Nimbus
