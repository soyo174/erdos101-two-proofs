import MomentExtract101

/-! A weakly convergent sequence supported on varying continuous zero sets.
The parameter can live in any topological space. -/

open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Mom101.Escape

variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : ℕ → Measure X} {T : Measure X}
    [∀ j, IsFiniteMeasure (K j)] [IsFiniteMeasure T]

theorem varying {D : Type*} [TopologicalSpace D] {d : ℕ → D} {a : D}
    (φ : C(D × X, ℝ)) (lim : Tendsto d atTop (𝓝 a))
    (weak : ∀ f : Test X, Tendsto (fun j => ∫ x, f x ∂K j) atTop (𝓝 (∫ x, f x ∂T)))
    (onGraph : ∀ j, ∀ᵐ x ∂K j, φ (d j,x) = 0) :
    ∀ᵐ x ∂T, φ (a,x) = 0 := by
  let f : Test X := ⟨fun x => |φ (a,x)|,
    (φ.continuous.comp (continuous_const.prodMk continuous_id)).abs⟩
  have c : Tendsto (fun j => ‖φ.curry a - φ.curry (d j)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := φ.curry a)).sub
      ((φ.curry.continuous.tendsto a).comp lim)).norm
  have q := c.mul (weak 1)
  rw [zero_mul] at q
  have nonneg (x) : 0 ≤ f x := abs_nonneg _
  have q' : Tendsto (fun j => ∫ x, f x ∂K j) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg nonneg) (fun j => ?_) q
    simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [onGraph j] with x hx
    have r := (φ.curry a - φ.curry (d j)).norm_coe_le_norm x
    change ‖φ (a,x) - φ (d j,x)‖ ≤ _ at r
    simpa [f,hx,Real.norm_eq_abs] using r
  have zero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall nonneg) (cint T f)).mp (tendsto_nhds_unique (weak f) q')
  exact zero.mono fun _ h => abs_eq_zero.mp h

def crush (t : ℝ) := t / (1 + |t|)

theorem crush_continuous : Continuous crush := by
  exact continuous_id.div (continuous_const.add continuous_id.abs)
    (fun x => ne_of_gt (by simpa only [id] using add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)))

theorem crush_gap (t : ℝ) : 1 - |crush t| = (1 + |t|)⁻¹ := by
  have h : 0 < 1 + |t| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  rw [crush,abs_div,abs_of_nonneg h.le,div_eq_mul_inv]
  have q := mul_inv_cancel₀ h.ne'
  rw [add_mul,one_mul] at q
  linarith

theorem crush_lt (t : ℝ) : |crush t| < 1 := by
  have h : 0 < 1 + |t| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)
  exact sub_pos.mp ((crush_gap t).symm ▸ inv_pos.mpr h)

theorem crush_rel (t : ℝ) : (1 - |crush t|) * t = crush t := by
  rw [crush_gap,crush,div_eq_inv_mul]

theorem crush_inj : Function.Injective crush := by
  intro a b hab
  have h := crush_rel a
  rw [hab,← crush_rel b] at h
  apply mul_left_cancel₀ (sub_pos.mpr (crush_lt b)).ne'
  simpa only [crush_rel] using h

end Mom101.Escape
