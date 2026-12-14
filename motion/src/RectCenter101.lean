import RectLeaf101

/-! Typical centers. Area differentiation is applied only to fixed measures.
Partition choice may depend on the center and the sequence of radii.
Neither countably uniform differentiation nor pointwise control of moving
leafwise partitions is required. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

theorem area_density (μ : Measure Pt) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂volume, ∃ D : ℝ,
      Tendsto (fun r : ℝ => μ.real (Metric.closedBall z r) / r^2) (𝓝[>] 0) (𝓝 D) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,μ.rnDeriv_lt_top volume]
    with z hd hf
  let c := (volume : Measure Pt).real (Metric.ball 0 1)
  have hc : c ≠ 0 :=
    (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne' (measure_ball_lt_top.ne)).ne'
  have h := ((ENNReal.tendsto_toReal hf.ne).comp hd).mul_const c
  refine ⟨_,h.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (μ (Metric.closedBall z r) / volume (Metric.closedBall z r)).toReal * c = _
  rw [ENNReal.toReal_div]
  change μ.real (Metric.closedBall z r) / volume.real (Metric.closedBall z r) * c = _
  have eq : Module.finrank ℝ Pt = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  have cr : 0 < r := hr
  rw [Measure.addHaar_real_closedBall volume z cr.le,eq]
  change _ / (r^2 * c) * c = _
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ hc]

theorem endpoint_vanish (μ : Measure Pt) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂volume, Tendsto (fun r : ℝ => μ.real (Metric.closedBall z r) / r)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [area_density μ] with z hz
  obtain ⟨D,h⟩ := hz
  have d : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have p := h.mul d
  rw [mul_zero] at p
  refine p.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have cr : 0 < r := hr
  rw [pow_two,div_mul_eq_div_div,div_mul_cancel₀ _ cr.ne']

theorem slowly {f : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ k, ∀ᶠ n in atTop, |f k n| ≤ b k) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    Tendsto (fun n => f (k n) n) atTop (𝓝 0) := by
  classical
  let k (n : ℕ) := Nat.findGreatest (fun i => |f i n| ≤ b i) n
  have tk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [h i,eventually_ge_atTop i] with n u v
    exact Nat.le_findGreatest v u
  refine ⟨k,tk,Metric.tendsto_nhds.mpr fun ε ep => ?_⟩
  filter_upwards [h 0,(tendsto_order.mp (hb.comp tk)).2 _ ep] with n u v
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt
    (Nat.findGreatest_spec (P := fun i => |f i n| ≤ b i) (Nat.zero_le n) u) v

/-- A fixed finite measure eventually dominates a suitably chosen
subsequence, with Radon-Nikodym upper bounds going to zero. -/
theorem bundle (μ : ℕ → Measure Pt) [∀ n, IsFiniteMeasure (μ n)]
    (dec : Tendsto (fun n => (μ n).real univ) atTop (𝓝 0)) :
    ∃ (l : ℕ → ℕ) (ρ : Measure Pt), Tendsto l atTop atTop ∧ IsFiniteMeasure ρ ∧
      ∀ n S, (μ (l n)).real S ≤ rad n * ρ.real S := by
  let v (n : ℕ) := (1/2:ℝ)^n
  have aux (n : ℕ) : ∃ m ≥ n, (μ m).real univ ≤ v n / ((n:ℝ)+1) := by
    have h : 0 < v n / ((n:ℝ)+1) := by unfold v; positivity
    exact ((eventually_ge_atTop n).and (dec.eventually_le_const h)).exists
  choose l ge le using aux
  let τ (n : ℕ) := ENNReal.ofReal ((n:ℝ)+1) • μ (l n)
  have e (n : ℕ) (S : Set Pt) : (τ n).real S = ((n:ℝ)+1) * (μ (l n)).real S := by
    unfold τ Measure.real
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have ft (n : ℕ) (S : Set Pt) : τ n S < ⊤ := by
    unfold τ
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have u (n : ℕ) : τ n univ ≤ ENNReal.ofReal (v n) := by
    rw [← ENNReal.ofReal_toReal (ft n univ).ne]
    apply ENNReal.ofReal_le_ofReal
    change (τ n).real univ ≤ v n
    rw [e,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (le n)
  let ρ := Measure.sum τ
  have finite : IsFiniteMeasure ρ := by
    constructor
    unfold ρ
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have s : Summable v := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (ENNReal.tsum_le_tsum u).trans_lt s.tsum_ofReal_lt_top
  refine ⟨l,ρ,tendsto_atTop_mono ge tendsto_id,finite,?_⟩
  intro n S
  have b : (τ n).real S ≤ ρ.real S :=
    ENNReal.toReal_mono (measure_lt_top ρ S).ne ((Measure.le_sum τ n) S)
  rw [e] at b
  rw [rad,one_div,le_inv_mul_iff₀ (by positivity)]
  exact b

/-- Applies even if the two sequences of fixed measures have no common
dominating law. The endpoint measures need not be uniformly bounded.
The exceptional set is independent of the shrinking radii. -/
def Calibrated (μ τ : ℕ → Measure Pt) (z : Pt) :=
  ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) →
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    Tendsto (fun n => (μ (k n)).real (Metric.closedBall z (r n)) / (r n)^2 +
      (τ (k n)).real (Metric.closedBall z (r n)) / r n) atTop (𝓝 0)

theorem typical (μ τ : ℕ → Measure Pt) [∀ n, IsFiniteMeasure (μ n)]
    [∀ n, IsFiniteMeasure (τ n)]
    (dec : Tendsto (fun n => (μ n).real univ) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume, Calibrated μ τ z := by
  obtain ⟨l,ρ,hl,ft,bd⟩ := bundle μ dec
  have ht : ∀ᵐ z ∂volume, ∀ k, Tendsto
      (fun r : ℝ => (τ k).real (Metric.closedBall z r)/r) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.mpr fun k => endpoint_vanish (τ k)
  filter_upwards [area_density ρ,ht] with z a b
  obtain ⟨D,h⟩ := a
  intro r hr
  let f (i n : ℕ) := (μ (l i)).real (Metric.closedBall z (r n)) / (r n)^2 +
    (τ (l i)).real (Metric.closedBall z (r n)) / r n
  have p : Tendsto (fun i => rad i * (D+1) + rad i) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using (rad_null.mul_const (D+1)).add rad_null
  have c (i : ℕ) : ∀ᶠ n in atTop, |f i n| ≤ rad i * (D+1) + rad i := by
    filter_upwards [hr.eventually self_mem_nhdsWithin,
      (h.comp hr).eventually_le_const (lt_add_one D),
      ((b (l i)).comp hr).eventually_le_const (rad_pos i)] with n rn u v
    have rn' : 0 < r n := rn
    unfold f
    rw [abs_of_nonneg (add_nonneg (div_nonneg measureReal_nonneg (sq_nonneg _))
      (div_nonneg measureReal_nonneg rn'.le))]
    refine add_le_add ?_ v
    refine (div_le_div_of_nonneg_right (bd i _) (sq_nonneg _)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left u (rad_pos i).le
  obtain ⟨k,hk,bk⟩ := slowly (f := f) p c
  exact ⟨l ∘ k,hl.comp hk,bk⟩

end
end Rect101.Shift
