import RectBand101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

/-- Differentiate area relative to the pushed-forward measure, not the
reverse, to avoid dropping a possible singular part. -/
theorem dominate (μ : Measure Pt) [IsFiniteMeasure μ] (K : ℝ) (kp : 0<K)
    (bd : ∀ (z : Pt) (r : ℝ), 0 < r →
      μ (Metric.closedBall z r) ≤ ENNReal.ofReal (K * r^2)) :
    ∃ L : ℝ, 0 < L ∧ μ ≤ ENNReal.ofReal L • volume := by
  let c := (volume : Measure Pt).real (Metric.ball 0 1)
  have cp : 0 < c :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne
  have dv : ∀ᵐ z ∂μ, ENNReal.ofReal (c/K) ≤ volume.rnDeriv μ z := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume μ] with z hz
    apply ge_of_tendsto hz
    filter_upwards [self_mem_nhdsWithin] with r hr
    have rp : 0 < r := hr
    have eq : Module.finrank ℝ Pt = 2 := by rw [Module.finrank_prod,Module.finrank_self]
    have v : volume (Metric.closedBall z r) = ENNReal.ofReal (r^2*c) := by
      rw [Measure.addHaar_closedBall volume z rp.le,eq,ENNReal.ofReal_mul (sq_nonneg _)]
      unfold c Measure.real
      rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    change ENNReal.ofReal (c/K) ≤ volume (Metric.closedBall z r) / μ (Metric.closedBall z r)
    have pos : volume (Metric.closedBall z r) ≠ 0 := by rw [v]; positivity
    apply (ENNReal.le_div_iff_mul_le (.inr pos) (.inl (measure_ne_top _ _))).mpr
    refine (mul_le_mul_right (bd z r rp) (ENNReal.ofReal (c/K))).trans_eq ?_
    rw [v,← ENNReal.ofReal_mul (div_pos cp kp).le]
    congr 1
    field_simp
  refine ⟨(c/K)⁻¹,by positivity,Measure.le_iff.mpr fun s hs => ?_⟩
  have u := (lintegral_mono_ae (ae_restrict_of_ae (s := s) dv)).trans
    (Measure.setLIntegral_rnDeriv_le s)
  rw [setLIntegral_const] at u
  rw [Measure.smul_apply,smul_eq_mul, ENNReal.ofReal_inv_of_pos (div_pos cp kp)]
  refine le_trans ?_ (mul_le_mul_right u (ENNReal.ofReal (c/K))⁻¹)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]

/-- Direct area domination for independent transverse pairs. Neither
weak convergence nor any differentiability of the rank map is an input. -/
theorem area (σ τ : Measure A) [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    {C m δ : ℝ} (cp : 0<C) (dp : 0<δ)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) :
    ∃ L : ℝ, 0 < L ∧ (σ.prod τ).map (D.rank ∘ D.point) ≤ ENNReal.ofReal L • volume := by
  have pr := D.rp dp
  exact dominate _ (32 * (C*D.ratio δ)^2) (by positivity)
    (fun z _ rp => D.disk cp dp rp da db low high z)

theorem scale {X : Type} [MeasurableSpace X] {μ ν θ : Measure X} {C R K : ℝ}
    (cp : 0<C) (p : μ ≤ ENNReal.ofReal C • ν) (q : ν ≤ ENNReal.ofReal R • θ)
    (kr : C*R ≤ K) : μ ≤ ENNReal.ofReal K • θ := by
  intro S
  refine (p S).trans ?_
  rw [Measure.smul_apply, Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  refine (mul_le_mul_right (q S) (ENNReal.ofReal C)).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul cp.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal kr) _

theorem budget (σ τ : Measure A) (η : Measure (A × A)) [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    {C m δ : ℝ} (cp : 0<C) (dp : 0<δ)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b)
    (hη : η ≤ ENNReal.ofReal C • σ.prod τ ∨ η ≤ ENNReal.ofReal C • τ.prod σ) :
    ∃ K : ℝ, D.K ≤ K ∧ η ≤ ENNReal.ofReal K • D.ν.prod D.ν ∧
      η.map (D.rank ∘ D.point) ≤ ENNReal.ofReal K • volume := by
  obtain ⟨L,_,h⟩ := D.area σ τ cp dp da db low high
  let K := max (D.K:ℝ) (max (C*(C*C)) (C*L))
  have upper : C * (C*C) ≤ K := le_max_of_le_right (le_max_left _ _)
  have lower : C * L ≤ K := le_max_of_le_right (le_max_right _ _)
  have both : ∃ ξ : Measure (A × A), η ≤ ENNReal.ofReal C • ξ ∧
      ξ ≤ (ENNReal.ofReal C • D.ν).prod (ENNReal.ofReal C • D.ν) ∧
      ξ.map (D.rank ∘ D.point) ≤ ENNReal.ofReal L • volume := by
    rcases hη with p|p
    · exact ⟨_,p,Measure.prod_mono da db,h⟩
    exact ⟨_,p,Measure.prod_mono db da,(D.transpose dp low high).le.trans h⟩
  obtain ⟨ξ,e,b,u⟩ := both
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul cp.le] at b
  have g := Measure.map_mono e (D.mf.comp D.mp)
  rw [Measure.map_smul] at g
  exact ⟨K,le_max_left _ _,scale cp e b upper,scale cp g u lower⟩

end
end Rect101.Shift.Cut.Sight.Cloud
