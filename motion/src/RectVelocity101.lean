import RectExit101
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace Rect101.Shift.Cut.Sight
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal
noncomputable section

local instance : MeasurableSpace C(ℝ,Pt) := borel _
local instance : BorelSpace C(ℝ,Pt) := ⟨rfl⟩

private theorem speed_pos {g : ℝ → Pt} {K : ℝ≥0} (lip : LipschitzWith K g)
    (f : Pt →L[ℝ] ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (ac : ρ ≪ volume)
    (rev : volume.restrict (Ioc (0:ℝ) 1) ≪ ρ)
    (e : ∀ t ∈ Ioo (0:ℝ) 1, f (g t) - f (g 0) = ρ.real (Ioc 0 t)) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), DifferentiableAt ℝ g x ∧ deriv g x ≠ 0 := by
  let b := fun x => (ρ.rnDeriv volume x).toReal
  have ib : Integrable b volume :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have hd : ∀ᵐ x, DifferentiableAt ℝ g x := lip.ae_differentiableAt
  have ht : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ Ioo (0:ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht,ae_restrict_of_ae hd,ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral ib.locallyIntegrable),
    rev.ae_le (Measure.rnDeriv_pos ac),ae_restrict_of_ae (Measure.rnDeriv_lt_top ρ volume)] with
    x hx dx ex pos fin
  have h : HasDerivAt (fun t => f (g t) - f (g 0)) (b x) x := by
    refine (ex 0).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [e _ hy,intervalIntegral.integral_of_le hy.1.le,Measure.setIntegral_toReal_rnDeriv ac]
  refine ⟨dx,fun zero => ?_⟩
  have eq := h.unique ((f.hasFDerivAt.comp_hasDerivAt x dx.hasDerivAt).sub_const (f (g 0)))
  rw [zero,map_zero] at eq
  exact (ENNReal.toReal_pos pos.ne' fin.ne).ne' eq

theorem positive_axis {g : ℝ → Pt}
    (f : Pt →L[ℝ] ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (ac : ρ ≪ volume)
    (rev : volume.restrict (Ioc (0:ℝ) 1) ≪ ρ)
    (e : ∀ t ∈ Ioo (0:ℝ) 1, f (g t) - f (g 0) = ρ.real (Ioc 0 t)) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), DifferentiableAt ℝ g x → 0 < f (deriv g x) := by
  let b := fun x => (ρ.rnDeriv volume x).toReal
  have ib : Integrable b volume :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))
  have ht : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ Ioo (0:ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht,ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral ib.locallyIntegrable),
    rev.ae_le (Measure.rnDeriv_pos ac),ae_restrict_of_ae (Measure.rnDeriv_lt_top ρ volume)] with
    x hx ex pos fin
  intro dx
  have h : HasDerivAt (fun t => f (g t) - f (g 0)) (b x) x := by
    refine (ex 0).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [e _ hy,intervalIntegral.integral_of_le hy.1.le,Measure.setIntegral_toReal_rnDeriv ac]
  rw [← h.unique ((f.hasFDerivAt.comp_hasDerivAt x dx.hasDerivAt).sub_const (f (g 0)))]
  exact ENNReal.toReal_pos pos.ne' fin.ne

theorem velocity_meas {A : Type} [MeasurableSpace A] {γ : A × ℝ → Pt} (m : Measurable γ)
    (cont : ∀ a, Continuous (fun t => γ (a,t))) :
    Measurable (fun i : A × ℝ => deriv (fun t => γ (i.1,t)) i.2) := by
  let g : A → C(ℝ,Pt) := fun a => ⟨_,cont a⟩
  let e : C(ℝ,Pt) → ℕ → Pt := fun u n => u (denseSeq ℝ n)
  have ce : Continuous e := continuous_pi fun _ => continuous_eval_const _
  have ie : Function.Injective e := by
    intro u v ev
    apply ContinuousMap.ext
    exact congrFun ((denseRange_denseSeq ℝ).equalizer u.continuous v.continuous ev)
  have mg : Measurable g := (ce.measurableEmbedding ie).measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => m.comp measurable_prodMk_right)
  let r := fun i : A × ℝ => (g i.1,i.2)
  have mr : Measurable r := (mg.comp measurable_fst).prodMk measurable_snd
  have cev : Continuous (Function.uncurry (fun u : C(ℝ,Pt) => (u : ℝ → Pt))) :=
    continuous_eval
  let v := fun i : A × ℝ => deriv (g i.1) i.2
  have mv : Measurable v := (measurable_deriv_with_param cev).comp mr
  exact mv

theorem velocity {A : Type} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
    {γ : A × ℝ → Pt} {K : ℝ≥0} (m : Measurable γ)
    (lip : ∀ a, LipschitzWith K (fun t => γ (a,t)))
    (forward : ∀ᵐ a ∂ν, ∃ (f : Pt →L[ℝ] ℝ) (ρ : Measure ℝ), IsFiniteMeasure ρ ∧
      ρ ≪ volume ∧ volume.restrict (Ioc (0:ℝ) 1) ≪ ρ ∧
      ∀ t ∈ Ioo (0:ℝ) 1, f (γ (a,t)) - f (γ (a,0)) = ρ.real (Ioc 0 t)) :
    ∃ v : A × ℝ → Pt, Measurable v ∧ (∀ i, ‖v i‖ ≤ K) ∧
    ∀ᵐ i ∂law ν, HasDerivAt (fun t => γ (i.1,t)) (v i) i.2 ∧ v i ≠ 0 := by
  let g : A → C(ℝ,Pt) := fun a => ⟨_,(lip a).continuous⟩
  let e : C(ℝ,Pt) → ℕ → Pt := fun u n => u (denseSeq ℝ n)
  have ce : Continuous e := continuous_pi fun _ => continuous_eval_const _
  have ie : Function.Injective e := by
    intro u v ev
    apply ContinuousMap.ext
    exact congrFun ((denseRange_denseSeq ℝ).equalizer u.continuous v.continuous ev)
  have mg : Measurable g := (ce.measurableEmbedding ie).measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => m.comp measurable_prodMk_right)
  let r := fun i : A × ℝ => (g i.1,i.2)
  have mr : Measurable r := (mg.comp measurable_fst).prodMk measurable_snd
  have cev : Continuous (Function.uncurry (fun u : C(ℝ,Pt) => (u : ℝ → Pt))) :=
    continuous_eval
  let v := fun i : A × ℝ => deriv (g i.1) i.2
  have mv : Measurable v := (measurable_deriv_with_param cev).comp mr
  refine ⟨v,mv,fun i => norm_deriv_le_of_lipschitz (lip _),?_⟩
  have md : MeasurableSet {i : A × ℝ | DifferentiableAt ℝ (g i.1) i.2 ∧ v i ≠ 0} :=
    ((measurableSet_of_differentiableAt_with_param ℝ cev).preimage mr).inter
      (measurableSet_eq_fun mv measurable_const).compl
  have prod : law ν = ν.prod (volume.restrict (Ioc (0:ℝ) 1)) := by
    have t : {p : A × ℝ | p.2 ∈ Ioc (0:ℝ) 1} = univ ×ˢ Ioc (0:ℝ) 1 := by ext; simp
    rw [law,t,← Measure.prod_restrict,Measure.restrict_univ]
  rw [prod]
  refine ((Measure.ae_prod_iff_ae_ae md).mpr ?_).mono fun _ h => ⟨h.1.hasDerivAt,h.2⟩
  filter_upwards [forward] with a ha
  obtain ⟨f,ρ,_,ac,rev,h⟩ := ha
  exact speed_pos (lip a) f ρ ac rev h

end
end Rect101.Shift.Cut.Sight
