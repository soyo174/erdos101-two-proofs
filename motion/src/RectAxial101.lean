import RectTransverse101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

open Sweep
omit [MetricSpace A] [BorelSpace A] in
theorem actual_clock (D : Sweep.Data A A) (a : A) (f : Pt →L[ℝ] ℝ)
    (pf : ∀ᵐ b ∂D.μ, 0 < f (D.u (a,b))) :
    ∃ (ρ : Measure ℝ), IsFiniteMeasure ρ ∧
      ρ ≪ volume ∧ volume.restrict (Ioc (0:ℝ) 1) ≪ ρ ∧
      ∀ t ∈ Ioo (0:ℝ) 1, f (D.path (a,t)) - f (D.path (a,0)) = ρ.real (Ioc 0 t) := by
  let w := fun j => ENNReal.ofReal (f (D.u (a,j)))
  have mw : Measurable w :=
    (f.continuous.measurable.comp (D.mu.comp measurable_prodMk_left)).ennreal_ofReal
  have fin : IsFiniteMeasure (D.μ.withDensity w) :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal (pf.mono (fun _ h => h.le))).mp
      (f.integrable_comp (D.int a)).hasFiniteIntegral).ne
  have rev : D.μ ≪ D.μ.withDensity w := by
    apply Measure.AbsolutelyContinuous.mk
    intro s _ h
    rw [withDensity_apply_eq_zero mw] at h
    refine le_bot_iff.mp ((measure_mono_ae ?_).trans h.le)
    filter_upwards [pf] with j hj
    exact fun t => ⟨ENNReal.ofReal_ne_zero_iff.mpr hj,t⟩
  have m : Measurable (fun j => D.T (a,j)) := D.mt.comp measurable_prodMk_left
  have sub := (withDensity_absolutelyContinuous D.μ w).map m
  rw [D.law] at sub
  refine ⟨(D.μ.withDensity w).map (fun j => D.T (a,j)),inferInstance,
    sub.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self),
    (D.law a) ▸ rev.map m,?_⟩
  intro t ht
  rw [← map_sub,D.diff a ht.1.le,← f.integral_comp_comm (D.int a).integrableOn,
    Measure.real,Measure.map_apply m measurableSet_Ioc,withDensity_apply _ (m measurableSet_Ioc),
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (pf.mono (fun _ h => h.le)))
      (f.integrable_comp (D.int a)).integrableOn.aestronglyMeasurable]


def axial (x : ℝ) : Pt →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ) - x • (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem forward_tangent :
    ∀ᵐ i ∂D.ν.prod D.ν, 0 < axial (D.x i.1) (D.tangent i) := by
  have m : Measurable (fun i : A × A => axial (D.x i.1) (D.tangent i)) :=
    D.mtangent.fst.sub ((D.mx.comp measurable_fst).mul D.mtangent.snd)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const m)).mpr
  refine Eventually.of_forall fun a => ?_
  have hp : ∀ᵐ b ∂D.ν, 0 < axial (D.x a) (D.jump (a,b)) := by
    filter_upwards [D.differ a] with b h
    rcases lt_or_gt_of_ne h with l | l
    · simp [jump,l.not_gt,normal,l,sub_eq_add_neg,axial]
    · simp [jump,l,normal,axial]
  obtain ⟨μ,fin,ac,rev,inc⟩ := actual_clock D.sweep a (axial (D.x a)) hp
  have p := positive_axis (g := fun t => D.sweep.path (a,t)) _ μ ac rev inc
  have d := ae_restrict_of_ae (s := Ioc (0:ℝ) 1)
    (μ := volume) (D.sweep.lip a).ae_differentiableAt_real
  have h := d.mp p
  rw [← D.push a] at h
  exact ae_of_ae_map (D.mq.comp measurable_prodMk_left).aemeasurable h

theorem inside_time : ∀ᵐ i ∂D.ν.prod D.ν, D.quant i ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [D.avoid_graph (w := fun _ => 0) measurable_const,
    D.avoid_graph (w := fun _ => 1) measurable_const] with i a b
  exact ⟨lt_of_le_of_ne measureReal_nonneg a.symm,lt_of_le_of_ne measureReal_le_one b⟩

theorem select_limit :
    ∀ᵐ i ∂D.ν.prod D.ν, Tendsto (D.select i.1) (𝓝 (D.quant i)) (𝓝 (D.cross i)) := by
  have bad (q : ℚ) :
      ∀ᵐ i ∂D.ν.prod D.ν, D.quant i ≠ Uniform.level (D.freq i.1) q :=
    D.avoid_graph (w := fun a => D.level (a,q)) (D.ml.comp (measurable_id.prodMk measurable_const))
  filter_upwards [D.inside_time,ae_all_iff.mpr bad] with i h nn
  have m := Uniform.mono (D.freq i.1)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨q,hq,jq⟩ := exists_rat_btwn hb
    have l : Uniform.level (D.freq i.1) q < D.quant i := lt_of_le_of_ne (m jq.le) (nn q).symm
    filter_upwards [Ioi_mem_nhds l,isOpen_Ioo.mem_nhds h] with y hy ht
    have e : Uniform.level (D.freq i.1) (D.select i.1 y) = y := Uniform.right _ ht
    exact hq.trans (lt_of_not_ge (fun eq => (not_lt_of_ge (m eq)) (by rwa [e])))
  · intro b hb
    obtain ⟨q,hq,jq⟩ := exists_rat_btwn hb
    have l : D.quant i < Uniform.level (D.freq i.1) q := lt_of_le_of_ne (m hq.le) (nn q)
    filter_upwards [Iio_mem_nhds l,isOpen_Ioo.mem_nhds h] with y hy ht
    have e : Uniform.level (D.freq i.1) (D.select i.1 y) = y := Uniform.right _ ht
    exact (lt_of_not_ge (fun eq => (not_lt_of_ge (m eq)) (by rwa [e]))).trans jq

def GoodLeaf (i : A × A) : Prop :=
  D.quant i ∈ Ioo (0:ℝ) 1 ∧ D.select i.1 (D.quant i) = D.cross i ∧
  ContinuousAt (D.select i.1) (D.quant i) ∧
  0 < axial (D.x i.1) (D.tangent i) ∧
  HasDerivAt (fun t => D.sweep.path (i.1,t)) (D.tangent i) (D.quant i)

theorem leaves : ∀ᵐ i ∂D.ν.prod D.ν, D.GoodLeaf i := by
  filter_upwards [D.inside_time,D.recover,D.select_limit,D.forward_tangent,D.tangent_ok]
    with i u a b c d
  exact ⟨u,a,show Tendsto _ _ _ from a.symm ▸ b,c,d⟩

end
end Rect101.Shift.Cut.Sight.Cloud
