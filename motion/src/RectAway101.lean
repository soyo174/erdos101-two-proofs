import RectAim101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

def away (d m : ℕ) := {i : A × A | 1 ≤ (d:ℝ)*m*|D.x i.2 - D.x i.1|}

theorem away_ms (d m : ℕ) : MeasurableSet (D.away d m) := by
  apply measurableSet_le measurable_const
  exact measurable_const.mul (continuous_abs.measurable.comp
    ((D.mx.comp measurable_snd).sub (D.mx.comp measurable_fst)))

variable [SecondCountableTopology A] [CompactSpace A] [Nonempty A]

theorem single_incline (δ : Measure (A × A)) [IsFiniteMeasure δ] (B : ℝ≥0∞) (bf : B ≠ ∞)
    (paid : δ.withDensity (fun v => ENNReal.ofReal |D.x v.2-D.x v.1|) ≤ B • D.ν.prod D.ν)
    (π : Kernel Pt (A × A)) [IsFiniteKernel π]
    (raw : volume ⊗ₘ π = δ.map (fun v => (D.rank (D.point v),v)))
    {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (j : Bool × ℤ) (n : ℕ) :
    ∀ᵐ z ∂volume, (π z).restrict (D.mask (incline m j) n ∩ D.away d m) ≤
      D.toll ((B.toReal+1)*(d:ℝ)) z • (D.passage.condKernel z).prod (D.passage.condKernel z) := by
  let κ := D.passage.condKernel
  let f := fun v : A × A => ENNReal.ofReal |D.x v.2-D.x v.1|
  let L := (d:ℝ)*m
  let C := (B.toReal+1)*d*m
  let S := D.away d m
  let α := δ.restrict S
  let β := π.restrict (D.away_ms d m)
  have sm : MeasurableSet S := D.away_ms d m
  have lp : 0<L := by unfold L;positivity
  have cp : 0<C := by unfold C;positivity
  have p : α ≤ ENNReal.ofReal C • D.ν.prod D.ν := by
    apply Measure.le_iff.mpr
    intro T mt
    have h := Measure.le_iff'.mp paid T
    rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ mt] at h
    have hs : α T ≤ ENNReal.ofReal L * ∫⁻ v in T, f v ∂δ := by
      unfold α
      rw [Measure.restrict_apply mt]
      calc
        δ (T ∩ S) = ∫⁻ _ in T ∩ S, (1:ℝ≥0∞) ∂δ := by simp
        _ ≤ ∫⁻ v in T ∩ S, ENNReal.ofReal L * f v ∂δ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (mt.inter sm)] with i hi
          unfold f
          rw [←ENNReal.ofReal_mul lp.le]
          exact ENNReal.one_le_ofReal.mpr hi.2
        _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (lintegral_mono_set inter_subset_left) _
    refine hs.trans ((mul_le_mul_right h _).trans ?_)
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc]
    apply mul_le_mul_left
    conv_lhs => rw [←ENNReal.ofReal_toReal bf,←ENNReal.ofReal_mul lp.le]
    apply ENNReal.ofReal_le_ofReal
    unfold C L
    linarith only [show 0<(d:ℝ)*m from lp]
  have eq : volume ⊗ₘ β = α.map (fun v => (D.rank (D.point v),v)) := by
    have mg : Measurable (fun v : A × A => (D.rank (D.point v),v)) :=
      (D.mf.comp D.mp).prodMk measurable_id
    ext T mt
    have w := congrArg (fun τ : Measure (Pt × A × A) => τ (T ∩ (Prod.snd ⁻¹' S))) raw
    have h := mt.inter (measurable_snd sm)
    simp only [Measure.compProd_apply h,Measure.map_apply mg h] at w
    unfold α β
    rw [Measure.compProd_apply mt,Measure.map_apply mg mt,Measure.restrict_apply (mg mt)]
    simp only [Kernel.restrict_apply,Measure.restrict_apply (measurable_prodMk_left mt)]
    exact w
  have h : ∀ᵐ z ∂volume, (β z).restrict (D.mask (incline m j) n) ≤
      ((D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹) • (κ z).prod (κ z)) := by
    have fin (z : Pt) : IsFiniteMeasure
        ((D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹) • (κ z).prod (κ z)) := by
      constructor
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (measure_lt_top _ _)
    apply rectangle_tests volume
    exact fun _ _ => D.axial_tests α β eq cp p κ (D.passage.disintegrate κ) mp j n
  filter_upwards [h] with z hz
  have e : D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹ = D.toll ((B.toReal+1)*d) z := by
    have ar := unitArea_pos
    unfold toll C
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have mh : 0<(m:ℝ) := by exact_mod_cast mp
    field_simp
  unfold β at hz
  rwa [Kernel.restrict_apply,Measure.restrict_restrict (D.mask_ms _ _),e] at hz
end
end Rect101.Shift.Cut.Sight.Cloud
