import RectPlan101
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Differentiation of center-dependent angular discrepancy tests.
All fixed continuous tests have a common exceptional set. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

def diskCost (f : Fn) (z : Pt) (r : ℝ) :=
  (∫ t in Metric.closedBall z r, |f t - f z|) / r^2

def diskUnit := (volume : Measure Pt).real (Metric.ball 0 1)

theorem diskArea (z : Pt) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Pt).real (Metric.closedBall z r) = r^2 * diskUnit := by
  have eq : Module.finrank ℝ Pt = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  rw [Measure.addHaar_real_closedBall volume z hr,eq]; rfl

theorem diskUnit_pos : 0 < diskUnit :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne'
    measure_ball_lt_top.ne

theorem diskCost_ae {f : Fn} (hf : LocallyIntegrable f) :
    ∀ᵐ z ∂volume, Tendsto (diskCost f z) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf] with z hz
  have e := (hz.comp (Besicovitch.tendsto_filterAt volume z)).mul_const diskUnit
  rw [zero_mul] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have p : 0 < r := hr
  simp only [Function.comp_apply,Real.norm_eq_abs,setAverage_eq,diskCost,
    smul_eq_mul, diskArea z p.le]
  rw [← div_eq_inv_mul,div_mul_eq_div_div,div_mul_cancel₀ _ diskUnit_pos.ne']

theorem diskCost_stable {f g : Fn} {c : ℝ} (f₀ : LocallyIntegrable f)
    (g₀ : LocallyIntegrable g) {z : Pt} {r : ℝ} (hr : 0 < r)
    (near : ∀ᵐ t ∂volume, |f t - g t| ≤ c) (hd : |f z - g z| ≤ c) :
    diskCost f z r ≤ diskCost g z r + (c+c) * diskUnit := by
  let J := Metric.closedBall z r
  have cp : IsCompact J := isCompact_closedBall _ _
  have ic (k : ℝ) : IntegrableOn (fun _ => k) J := integrableOn_const cp.measure_lt_top.ne
  have x := ((f₀.integrableOn_isCompact cp).sub (ic (f z))).abs
  have y := ((g₀.integrableOn_isCompact cp).sub (ic (g z))).abs
  have v := ic (c+c)
  have u : (∫ t in J, |f t-f z|) ≤ (∫ t in J, |g t-g z|) + ∫ _ in J, c+c := by
    refine le_trans (integral_mono_ae x (y.add v) ?_) (integral_add y v).le
    filter_upwards [ae_restrict_of_ae near] with t ht
    change |f t - f z| ≤ |g t-g z| + (c+c)
    linarith only [abs_sub_le (f t) (g t) (f z), abs_sub_le (g t) (g z) (f z),ht,hd,
      abs_sub_comm (g z) (f z)]
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at u
  unfold J at u
  rw [diskArea z hr.le] at u
  unfold diskCost
  refine (div_le_div_of_nonneg_right u (sq_nonneg _)).trans ?_
  rw [add_div,show r^2 * diskUnit * (c+c) = (c+c) * diskUnit * r^2 by ring,
    mul_div_cancel_right₀ _ (sq_pos_of_pos hr).ne']

variable {A : Type} [MetricSpace A] [CompactSpace A]

theorem allTests [SecondCountableTopology A] (M : C(A,ℝ) → Fn)
    (hi : ∀ h, LocallyIntegrable (M h))
    {K : ℝ} (kp : 0 ≤ K)
    (hb : ∀ᵐ z ∂volume, ∀ f g, |M f z - M g z| ≤ K * Dist.dist f g) :
    ∀ᵐ z ∂volume, ∀ h, Tendsto (diskCost (M h) z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u,dense⟩ := TopologicalSpace.exists_dense_seq C(A,ℝ)
  have h : ∀ᵐ z ∂volume, ∀ i, Tendsto (diskCost (M (u i)) z) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.mpr fun _ => diskCost_ae (hi _)
  filter_upwards [h,hb] with z hz bz
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have dp := diskUnit_pos
  have p : 0 < 2*K*diskUnit+1 := by positivity
  obtain ⟨i,di⟩ := dense.exists_dist_lt f (div_pos (half_pos ep) p)
  have sm : (K*Dist.dist f (u i) + K*Dist.dist f (u i)) * diskUnit < ε/2 := by
    linarith only [(lt_div_iff₀ p).mp di, dist_nonneg (x := f) (y := u i)]
  filter_upwards [self_mem_nhdsWithin,(hz i).eventually_lt_const (half_pos ep)] with r hr he
  have l := diskCost_stable (hi f) (hi (u i)) (z := z) (r := r) hr
    (hb.mono fun _ m => m f (u i)) (bz f _)
  have nn : 0 ≤ diskCost (M f) z r :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  linarith only [l,sm,he]

variable [MeasurableSpace A] [BorelSpace A]

def observe (β : Pt → Measure A) (h : C(A,ℝ)) (z : Pt) := ∫ a, h a ∂β z

theorem test_bound {β : Pt → Measure A} [∀ z, IsFiniteMeasure (β z)] {K : ℝ} {z : Pt}
    (b : (β z).real univ ≤ K) (f g : C(A,ℝ)) :
    |observe β f z - observe β g z| ≤ K * Dist.dist f g := by
  have i : Integrable f (β z) := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have j : Integrable g (β z) := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  unfold observe
  rw [← integral_sub i j,←Real.norm_eq_abs,mul_comm]
  refine (norm_integral_le_of_norm_le_const
    (C := Dist.dist f g) ?_).trans (mul_le_mul_of_nonneg_left b dist_nonneg)
  exact Eventually.of_forall fun a => by
    rw [←dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _

theorem simultaneous [SecondCountableTopology A] (β : Pt → Measure A)
    [∀ z, IsFiniteMeasure (β z)] {K : ℝ} (kp : 0 ≤ K)
    (hb : ∀ᵐ z ∂volume, (β z).real univ ≤ K)
    (hi : ∀ h, LocallyIntegrable (observe β h)) :
    ∀ᵐ z ∂volume, ∀ f : C(A,ℝ), (∀ᵐ a ∂β z, f a = 0) →
      Tendsto (fun r => (∫ t in Metric.closedBall z r, |observe β f t|) / r^2)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [allTests (observe β) hi kp (hb.mono fun _ b => test_bound b)] with z hz
  intro f h
  have u : observe β f z = 0 := by
    unfold observe
    exact (integral_congr_ae h).trans (integral_zero _ _)
  have v := hz f
  unfold diskCost at v
  simpa only [u,sub_zero] using v


/-- A continuous pair of vectors may be chosen *after* the center.
This is the directional payment for the retained incidence law. -/
theorem direction [SecondCountableTopology A] (β : Pt → Measure A)
    [∀ z, IsFiniteMeasure (β z)] {K : ℝ} (kp : 0 ≤ K)
    (hb : ∀ᵐ z ∂volume, (β z).real univ ≤ K)
    (hi : ∀ h, LocallyIntegrable (observe β h)) :
    ∀ᵐ z ∂volume, ∀ D V : C(A,Pt), (∀ᵐ a ∂β z, D a = V a) →
      ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ n, (∫ t in Metric.closedBall z (r n), ∫ a, ‖D a - V a‖ ∂β t) = ε n * (r n)^2 := by
  filter_upwards [simultaneous β kp hb hi] with z hz
  intro D V h r pos small
  let f : C(A,ℝ) := ⟨fun a => ‖D a - V a‖,(D.continuous.sub V.continuous).norm⟩
  have ef : ∀ᵐ a ∂β z, f a = 0 := by
    filter_upwards [h] with a ha
    change ‖D a - V a‖ = 0
    rw [ha,sub_self,norm_zero]
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small,Eventually.of_forall pos⟩
  refine ⟨_,(hz f ef).comp hr,?_⟩
  intro n
  simp only [Function.comp_apply,div_mul_cancel₀ _ (sq_pos_of_pos (pos n)).ne']
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (abs_of_nonneg (show 0 ≤ observe β f t from
      integral_nonneg fun a => norm_nonneg (D a - V a))).symm)

end
end Rect101.Shift
