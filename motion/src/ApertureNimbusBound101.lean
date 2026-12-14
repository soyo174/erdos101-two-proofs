import ApertureNimbusRent101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
open ProbabilityTheory
open Burst.Meter (Cards)
variable {Q : Type} {J : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [CompactSpace L]
theorem test_bound {ν₁ ν₂ : Measure L} [IsFiniteMeasure ν₂]
    (b : ∀ g : L → ℝ, Continuous g → (∀a, 0 ≤ g a) →
      (∫⁻ a, ENNReal.ofReal (g a) ∂ν₁) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂ν₂) : ν₁ ≤ ν₂ := by
  have bounded : ν₁ univ ≤ ν₂ univ := by
    simpa using b (fun _ => 1) continuous_const (by simp)
  have : IsFiniteMeasure ν₁ := ⟨bounded.trans_lt (measure_lt_top _ _)⟩
  apply Measure.le_iff.mpr
  intro E me
  rw [me.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun F => iSup_le fun sub => iSup_le fun c => ?_
  by_contra! r
  obtain ⟨U,eu,ou,lt⟩ := E.exists_isOpen_lt_of_lt _ r
  obtain ⟨g,g₀,g₁,range'⟩ := exists_continuous_zero_one_of_isClosed ou.isClosed_compl c
    (Set.disjoint_left.mpr fun a n h => n (eu (sub h)))
  have low : ν₁ F ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂ν₁ := by
    rw [←lintegral_indicator_one c.measurableSet]
    apply lintegral_mono
    intro a
    by_cases h : a ∈ F
    · simp [h,show g a=1 from g₁ h]
    simp [h]
  have high : (∫⁻ a, ENNReal.ofReal (g a) ∂ν₂) ≤ ν₂ U := by
    rw [←lintegral_indicator_one ou.measurableSet]
    apply lintegral_mono
    intro a
    by_cases h : a ∈ U
    · simp only [Set.indicator_of_mem h,Pi.one_apply]
      simpa using ENNReal.ofReal_le_ofReal (range' a).2
    simp [h,show g a=0 from g₀ h]
  exact (not_lt_of_ge (low.trans ((b g g.continuous fun a => (range' a).1).trans high))) lt

theorem test_tendsto {νs : ℕ → ProbabilityMeasure L} {ν₀ : ProbabilityMeasure L}
    (t : Tendsto νs (asFilter A) (𝓝 ν₀)) (g : L → ℝ) (cg : Continuous g) (ng : ∀a, 0 ≤ g a) :
    Tendsto (fun n => ∫⁻ a, ENNReal.ofReal (g a) ∂(νs n : Measure L)) (asFilter A)
      (𝓝 (∫⁻ a, ENNReal.ofReal (g a) ∂(ν₀ : Measure L))) := by
  let h : C(L,ℝ≥0) := ⟨fun a => ⟨g a,ng a⟩,cg.subtype_mk _⟩
  let f := BoundedContinuousFunction.mkOfCompact h
  have eq (a) : ENNReal.ofReal (g a) = (f a : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (ng a)
  simp only [eq]
  exact ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp t f

omit [CompactSpace L] in
theorem test_up {μ : Measure L} (w g : L → ℝ) (cw : Continuous w) (nw : ∀x,0≤w x)
    (cg : Continuous g) (ng : ∀x,0≤g x) {B : ℝ≥0∞}
    (h : ∀a:ℝ,0<a→(∫⁻ z, ENNReal.ofReal (max (w z - a) 0 * g z) ∂μ) ≤ B) :
    (∫⁻ z, ENNReal.ofReal (w z * g z) ∂μ) ≤ B := by
  let b (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) (z : L) := ENNReal.ofReal (max (w z - b n) 0 * g z)
  have cf (n) : Measurable (F n) := by
    exact (((cw.sub continuous_const).max continuous_const).mul cg).measurable.ennreal_ofReal
  have t (z : L) : Tendsto (fun n => F n z) atTop (𝓝 (ENNReal.ofReal (w z*g z))) := by
    have q : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have r := ENNReal.tendsto_ofReal ((((tendsto_const_nhds (x:=w z)).sub q).max
      (tendsto_const_nhds (x:=(0:ℝ)))).mul (tendsto_const_nhds (x:=g z)))
    simpa only [sub_zero,max_eq_left (nw z)] using r
  have mon : Monotone F := by
    intro i j ij z
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left ?_ _) le_rfl) (ng z)
    unfold b
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right ij 1)
  have ed (z : L) : ENNReal.ofReal (w z*g z) = ⨆ n, F n z := by
    exact tendsto_nhds_unique (t z) (tendsto_atTop_iSup (fun i j h => mon h z))
  simp_rw [ed]
  rw [lintegral_iSup cf mon]
  exact iSup_le fun n => h _ (by unfold b; positivity)

end
end Aperture101.Motion.Nimbus
