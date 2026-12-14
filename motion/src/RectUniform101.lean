import RectSweep101
import Mathlib.Probability.CDF
namespace Rect101.Shift.Cut.Sight.Sweep.Uniform
open Set MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
def level (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Iic t)
theorem mono : Monotone (level μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
variable [NullSingletonClass μ]
theorem cont : Continuous (level μ) := by
  let g (t : ℝ) := (Iic t).indicator (1 : ℝ → ℝ)
  have h : level μ = fun t => ∫ x, g t x ∂μ :=
    funext fun t => (integral_indicator_one measurableSet_Iic).symm
  rw [h,continuous_iff_continuousAt]
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ => (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Iic r <;> simp [g,hx]
  · exact integrable_const _
  · have ne : ∀ᵐ x ∂μ, x ≠ t := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton (μ:=μ) t
    filter_upwards [ne] with x hx
    apply tendsto_const_nhds.congr'
    rcases hx.lt_or_gt with ht|ht
    · filter_upwards [lt_mem_nhds ht] with r hr
      simp only [g,indicator_of_mem (show x ∈ Iic t from ht.le),
        indicator_of_mem (show x ∈ Iic r from (show x < r from hr).le)]
    · filter_upwards [gt_mem_nhds ht] with r hr
      simp only [g,indicator_of_notMem (show x ∉ Iic t from ht.not_ge),
        indicator_of_notMem (show x ∉ Iic r from (show r < x from hr).not_ge)]

theorem onto {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ∃ x, level μ x = t := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const ht.1).exists
  obtain ⟨y,hy⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt ht.2).exists
  rw [cdf_eq_real] at hx hy
  exact intermediate_value_univ x y (cont μ) (show t ∈ Icc (level μ x) (level μ y) from ⟨hx.le,hy.le⟩)

def inverse (t : ℝ) : ℝ := if h : t ∈ Ioo (0:ℝ) 1 then (onto μ h).choose else 0
theorem right {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : level μ (inverse μ t) = t := by
  rw [inverse,dif_pos ht]; exact (onto μ ht).choose_spec
theorem ordered : MonotoneOn (inverse μ) (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  rcases h.eq_or_lt with e|e
  · exact e ▸ le_rfl
  · by_contra! bad
    have q := mono μ bad.le
    rw [right μ hx,right μ hy] at q
    exact e.not_ge q
theorem push : μ.map (level μ) = volume.restrict (Ioc (0:ℝ) 1) := by
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply (mono μ).measurable measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  by_cases h : 1 ≤ a
  · have eq : level μ ⁻¹' Iic a = univ := eq_univ_of_forall (fun x => measureReal_le_one.trans h)
    rw [eq,measure_univ,inter_eq_self_of_subset_right (fun _ hx => hx.2.trans h),
      Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]
  have h1 := not_le.mp h
  have eq : Iic a ∩ Ioc (0:ℝ) 1 = Ioc 0 a :=
    Set.ext (fun _ => ⟨fun e => ⟨e.2.1,e.1⟩,fun e => ⟨e.2,e.1,e.2.trans h1.le⟩⟩)
  rw [eq,Real.volume_Ioc,sub_zero]
  let s := level μ ⁻¹' Iic a
  by_cases ne : s.Nonempty
  · obtain ⟨y,hy⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt h1).exists
    rw [cdf_eq_real] at hy
    have B : BddAbove s := ⟨y, fun x hx => le_of_not_gt fun q =>
      not_le.mpr hy ((mono μ q.le).trans hx)⟩
    have cs : IsClosed s := isClosed_Iic.preimage (cont μ)
    have le : level μ (sSup s) ≤ a := cs.csSup_mem ne B
    have ha : level μ (sSup s) = a := by
      apply le_antisymm le
      by_contra! b
      obtain ⟨t,ht,ta⟩ := exists_between b
      obtain ⟨x,hx⟩ := onto μ (show t ∈ Ioo (0:ℝ) 1 from
        ⟨lt_of_le_of_lt measureReal_nonneg ht,ta.trans h1⟩)
      exact ht.not_ge (hx ▸ mono μ (le_csSup B (show x ∈ s from hx.le.trans ta.le)))
    have e : s = Iic (sSup s) := Set.ext fun _ =>
      ⟨fun hx => le_csSup B hx,fun hx => (mono μ hx).trans le⟩
    change μ s = _
    rw [e,← ha,level,ofReal_measureReal]
  · have u : a ≤ 0 := le_of_not_gt fun b =>
      let ⟨x,hx⟩ := onto μ (show a ∈ Ioo (0:ℝ) 1 from ⟨b,h1⟩)
      ne ⟨x,hx.le⟩
    change μ s = _
    rw [not_nonempty_iff_eq_empty.mp ne,measure_empty,ENNReal.ofReal_of_nonpos u]
end
end Rect101.Shift.Cut.Sight.Sweep.Uniform
