import RectCapture101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

def unitArea := (volume : Measure Pt).real (Metric.ball 0 1)
theorem unitArea_pos : 0 < unitArea :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne

theorem kernel_density {Y : Type} [MeasurableSpace Y]
    (μ : Measure Pt) [SigmaFinite μ] (κ : Kernel Pt Y) [IsFiniteKernel κ]
    [IsFiniteMeasure (μ ⊗ₘ κ)] {S : Set Y} (hs : MeasurableSet S)
    {L : ℝ} (lp : 0 < L) :
    ∀ᵐ z ∂volume, Tendsto (fun r : ℝ =>
      (μ ⊗ₘ κ).real (Metric.closedBall z (L*r) ×ˢ S) / r^2)
      (𝓝[>] 0) (𝓝 ((κ z).real S * (μ.rnDeriv volume z).toReal * unitArea * L^2)) := by
  let m := μ.withDensity (fun z => κ z S)
  have eq (T : Set Pt) (mt : MeasurableSet T) : (μ ⊗ₘ κ) (T ×ˢ S) = m T := by
    unfold m
    rw [withDensity_apply _ mt,Measure.compProd_apply_prod mt hs]
  have : IsFiniteMeasure m := ⟨(eq univ MeasurableSet.univ ▸
      (measure_lt_top (μ ⊗ₘ κ) (univ ×ˢ S)) : m univ < ∞)⟩
  have id : m.rnDeriv volume =ᵐ[volume] fun z => κ z S * μ.rnDeriv volume z :=
    Measure.rnDeriv_withDensity_left (κ.measurable_coe hs).aemeasurable
      (Eventually.of_forall (fun z => measure_ne_top _ _))
  have tl : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,_root_.id_eq] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul L
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos lp hr
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv m volume,m.rnDeriv_lt_top volume,id]
    with z hz hf hid
  have h := (((ENNReal.tendsto_toReal hf.ne).comp hz).comp tl).mul_const unitArea
  have h' := h.mul_const (L^2)
  rw [hid,ENNReal.toReal_mul] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (m (Metric.closedBall z (L*r)) / volume (Metric.closedBall z (L*r))).toReal *
    unitArea * L^2 = _
  have rp : 0 < r := hr
  rw [ENNReal.toReal_div]
  change _ / volume.real (Metric.closedBall z (L*r)) * unitArea * L^2 = _
  have e : Module.finrank ℝ Pt = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  rw [Measure.addHaar_real_closedBall volume z (mul_pos lp rp).le,e]
  change _ / ((L*r)^2 * unitArea) * unitArea * L^2 = _
  rw [Measure.real,eq _ measurableSet_closedBall]
  have c := unitArea_pos
  field_simp

variable (γ : Measure (Fin 4 → A)) [IsFiniteMeasure γ]
  (ρ : Kernel Pt (Fin 4 → A)) [IsFiniteKernel ρ]
  (h : volume ⊗ₘ ρ = γ.map (fun w => (D.rank (D.point (w 0,w 1)),w)))
  {C : ℝ} (hC : 0<C)
  (pair : γ.map (fun w => (w 0,w 1)) ≤ ENNReal.ofReal C • D.ν.prod D.ν)

omit [IsFiniteMeasure γ] [IsFiniteKernel ρ] in
include h hC pair in
theorem raw_capture {S T : Set A} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (z : Pt) {r : ℝ} (rp : 0<r) (rl : r≤1) :
    (volume ⊗ₘ ρ).real (Metric.closedBall z r ×ˢ ((fun w => (w 0,w 1)) ⁻¹' (S ×ˢ T))) / r^2 ≤
      C * (D.passage.real (Metric.closedBall z (((D.K:ℝ)+1)*r) ×ˢ S) / r^2) *
      (D.passage.real (Metric.closedBall z (((D.K:ℝ)+1)*r) ×ˢ T) / r^2) := by
  have f : Measurable (fun w : Fin 4 → A => (w 0,w 1)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have g : Measurable (fun w : Fin 4 → A => (D.rank (D.point (w 0,w 1)),w)) :=
    ((D.mf.comp D.mp).comp f).prodMk measurable_id
  have ea : (volume ⊗ₘ ρ) (Metric.closedBall z r ×ˢ ((fun w => (w 0,w 1)) ⁻¹' (S ×ˢ T))) =
      γ.map (fun w => (w 0,w 1)) (D.hit z r S T) := by
    unfold hit
    rw [h,Measure.map_apply g (measurableSet_closedBall.prod
      (f (hs.prod ht))),Measure.map_apply f
      (((D.mf.comp D.mp) measurableSet_closedBall).inter (hs.prod ht))]
    rfl
  have hg := Measure.le_iff'.mp pair (D.hit z r S T)
  rw [Measure.smul_apply,smul_eq_mul] at hg
  have c := D.capture (z := z) rl hs ht
  have p := (mul_le_mul_right hg ((ENNReal.ofReal r)^2)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_right c _))
  have u := ENNReal.toReal_mono (by finiteness) p
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal rp.le,
    ENNReal.toReal_ofReal hC.le] at u
  simp only [Measure.real,ea]
  field_simp
  rw [mul_comm r ((D.K:ℝ)+1)]
  linarith only [u]

end
end Rect101.Shift.Cut.Sight.Cloud
