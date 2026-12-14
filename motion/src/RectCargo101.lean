import RectNet101
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

/-- A scalar current carried by an arbitrary measurable family of locations.
No absolute continuity with respect to area is needed here. -/
structure Cargo where
  α : Type
  [space : MeasurableSpace α]
  μ : @Measure α space
  pt : α → Pt
  val : α → ℝ
  loc : @Measurable α Pt space _ pt
  wt : Integrable val μ

attribute [instance] Cargo.space

namespace Cargo
def test (A : Cargo) (u : Fn) := ∫ a, u (A.pt a) * A.val a ∂A.μ
def smear (A : Cargo) (u : Fn) (z : Pt) := A.test (fun t => u (z-t))

theorem good (A : Cargo) {u : Fn} (cu : Continuous u) (su : HasCompactSupport u) :
    Integrable (fun a => u (A.pt a) * A.val a) A.μ := by
  obtain ⟨C,hC⟩ := su.exists_bound_of_continuous cu
  exact A.wt.bdd_mul (cu.measurable.comp A.loc).aestronglyMeasurable
    (Eventually.of_forall fun a => hC _)

theorem test_neg (A : Cargo) (u : Fn) : A.test (-u) = -A.test u := by
  simp only [test,Pi.neg_apply,neg_mul,integral_neg]

theorem smooth (A : Cargo) {u : Fn} (cu : Continuous u)
    {K : ℝ} (bu : ∀ t, ‖u t‖ ≤ K) : Continuous (A.smear u) := by
  unfold smear test
  exact continuous_of_dominated
    (fun z => ((cu.measurable.comp (measurable_const.sub A.loc)).aestronglyMeasurable.mul
      A.wt.aestronglyMeasurable))
    (fun z => Eventually.of_forall fun a => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bu _) (norm_nonneg _))
    (A.wt.norm.const_mul K)
    (Eventually.of_forall fun a => (cu.comp (continuous_id.sub continuous_const)).mul
      continuous_const)

def partialD (u : Fn) (e : Pt) (z : Pt) := fderiv ℝ u z e

theorem partial_bound {u : Fn} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) (e : Pt) :
    ∃ K : ℝ, ∀ t, ‖partialD u e t‖ ≤ K := by
  obtain ⟨B,b⟩ := (su.fderiv ℝ).exists_bound_of_continuous (cu.continuous_fderiv one_ne_zero)
  exact ⟨B * ‖e‖,fun t => ((fderiv ℝ u t).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))⟩

theorem smooth' (A : Cargo) {u : Fn} (cu : ContDiff ℝ 1 u)
    (su : HasCompactSupport u) (e : Pt) : Continuous (A.smear (partialD u e)) := by
  obtain ⟨_,b⟩ := partial_bound cu su e
  exact A.smooth ((cu.continuous_fderiv one_ne_zero).clm_apply continuous_const) b

theorem derivative (A : Cargo) {u : Fn} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u)
    {γ : ℝ → Pt} {e : Pt} (hγ : ∀ t, HasDerivAt γ e t) (x : ℝ) :
    HasDerivAt (fun t => A.smear u (γ t)) (A.smear (partialD u e) (γ x)) x := by
  let f : ℝ → A.α → ℝ := fun t a => u (γ t - A.pt a) * A.val a
  let g : ℝ → A.α → ℝ := fun t a => partialD u e (γ t - A.pt a) * A.val a
  obtain ⟨B,b⟩ := su.exists_bound_of_continuous cu.continuous
  have ci (t : ℝ) : Integrable (f t) A.μ :=
    A.wt.bdd_mul (cu.continuous.measurable.comp (measurable_const.sub
      A.loc)).aestronglyMeasurable (Eventually.of_forall fun _ => b _)
  obtain ⟨K,k⟩ := partial_bound cu su e
  have pc : Continuous (partialD u e) :=
    (cu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have gi : Integrable (g x) A.μ :=
    A.wt.bdd_mul (pc.measurable.comp (measurable_const.sub
      A.loc)).aestronglyMeasurable (Eventually.of_forall fun _ => k _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (x₀ := x) univ_mem (Eventually.of_forall fun t => (ci t).aestronglyMeasurable) (ci x)
    gi.aestronglyMeasurable ?_ (A.wt.norm.const_mul K) ?_).2
  · refine Eventually.of_forall fun a t _ => ?_
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (k _) (norm_nonneg _)
  · exact Eventually.of_forall fun a t _ =>
      (((cu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        ((hγ t).sub_const (A.pt a))).mul_const (A.val a))

end Cargo

scoped instance planeHaar : (volume : Measure Pt).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

abbrev Bump := ContDiffBump (0 : Pt)
def kernel (σ : Bump) : Fn := σ.normed volume
def checkAt (σ : Bump) (z t : Pt) := kernel σ (z - t)
def smoothFn (σ : Bump) (x : Fn) (z : Pt) := ∫ t, checkAt σ z t * x t

theorem kreg (σ : Bump) : ContDiff ℝ 1 (kernel σ) := σ.contDiff_normed (n := 1)
theorem kcp (σ : Bump) : HasCompactSupport (kernel σ) := σ.hasCompactSupport_normed
theorem kpos (σ : Bump) (z t : Pt) : 0 ≤ checkAt σ z t := σ.nonneg_normed _

theorem test_deriv (σ : Bump) (z e : Pt) :
    Cargo.partialD (checkAt σ z) e = -(fun t => Cargo.partialD (kernel σ) e (z-t)) := by
  ext t
  have h := ((kreg σ).differentiable one_ne_zero (z-t)).hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub z)
  change HasFDerivAt (checkAt σ z) _ t at h
  simp [Cargo.partialD,h.fderiv]

theorem test_reg (σ : Bump) (z : Pt) : ContDiff ℝ 1 (checkAt σ z) :=
  (kreg σ).comp (contDiff_const.sub contDiff_id)

theorem test_support (σ : Bump) (z : Pt) :
    tsupport (checkAt σ z) ⊆ Metric.closedBall z σ.rOut := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro t ht
  have h : z-t ∈ Function.support (σ.normed volume) := ht
  rw [σ.support_normed_eq,Metric.mem_ball,dist_zero_right] at h
  simpa only [Metric.mem_closedBall,dist_eq_norm_sub'] using h.le

theorem smooth_cont {x : Fn} (ix : Integrable x) (σ : Bump) :
    Continuous (smoothFn σ x) := by
  let c : Cargo := ⟨Pt,volume,id,x,measurable_id,ix⟩
  obtain ⟨_,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
  exact c.smooth (kreg σ).continuous b

theorem smooth_bound {x : Fn} {C : ℝ} (ix : Integrable x)
    (bx : ∀ᵐ t ∂volume, |x t| ≤ C) (σ : Bump) (z : Pt) :
    |smoothFn σ x z| ≤ C := by
  have it : Integrable (checkAt σ z) :=
    (ContDiffBump.integrable_normed σ (μ := volume)).comp_sub_left z
  have ti : ∫ t, checkAt σ z t = 1 :=
    (integral_sub_left_eq_self (kernel σ) volume z).trans σ.integral_normed
  obtain ⟨_,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
  have i : Integrable (fun t => checkAt σ z t * x t) :=
    ix.bdd_mul it.aestronglyMeasurable (Eventually.of_forall fun t => b _)
  unfold smoothFn
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae i.abs (it.mul_const C) ?_).trans ?_)
  · filter_upwards [bx] with t ht
    rw [abs_mul,abs_of_nonneg (kpos σ z t)]
    exact mul_le_mul_of_nonneg_left ht (kpos σ z t)
  · rw [integral_mul_const,ti,one_mul]

theorem smear_cost {R : Set Pt} (cp : IsCompact R) (σ : Bump)
    {μ : Measure Pt} [IsFiniteMeasure μ] {e : Fn} (ce : Continuous e)
    (bd : ∀ z ∈ R, |e z| ≤ ∫ t, checkAt σ z t ∂μ) :
    (∫ z in R, |e z|) ≤ μ.real univ := by
  have inst : IsFiniteMeasure (volume.restrict R) := ⟨by
    simpa using cp.measure_lt_top (μ := volume)⟩
  obtain ⟨K,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
  have cfg : Continuous (Function.uncurry (checkAt σ)) :=
    (kreg σ).continuous.comp (continuous_fst.sub continuous_snd)
  have ig : Integrable (Function.uncurry (checkAt σ)) ((volume.restrict R).prod μ) :=
    (integrable_const K).mono' cfg.aestronglyMeasurable
      (Eventually.of_forall fun _ => b _)
  refine (setIntegral_mono_on (ce.abs.continuousOn.integrableOn_compact cp)
    ig.integral_prod_left cp.measurableSet bd).trans ?_
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap ig]
  refine (integral_mono_ae ig.integral_prod_right (integrable_const (1:ℝ)) ?_).trans ?_
  · apply Eventually.of_forall
    intro t
    refine (setIntegral_le_integral
      ((ContDiffBump.integrable_normed σ (μ := volume)).comp_sub_right t)
      (Eventually.of_forall fun z => kpos σ z t)).trans ?_
    exact le_of_eq ((integral_sub_right_eq_self (kernel σ) t).trans σ.integral_normed)
  · simp

end
end Rect101.Shift
