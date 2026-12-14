import EscapeInner101
import Mathlib.Analysis.Calculus.ContDiff.Convolution
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {g : Pt → E}

def blurred (σ : Bump) (f : Pt → E) :=
  convolution (kernel σ) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

omit [ProperSpace E] in
theorem blur_smooth {f : Pt → E} (σ : Bump) (hi : Integrable f) :
    ContDiff ℝ (2:ℕ) (blurred σ f) :=
  (kcp σ).contDiff_convolution_left _ (σ.contDiff_normed (n := 2)) hi.locallyIntegrable

theorem blur_conv {f : Pt → E} (hi : Integrable f) :
    ∀ᵐ z ∂volume, Tendsto (fun n => blurred (candle n) f z) atTop (𝓝 (f z)) := by
  have b : ∀ᶠ n in atTop, (candle n).rOut ≤ 2*(candle n).rIn :=
    Eventually.of_forall fun _ => by change rad _ ≤ 2*(rad _/2); linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := candle) rad_null b hi.locallyIntegrable

theorem blur_step {σ : Bump} {f : Pt → E} (hi : Integrable f)
    {v : Pt} {L : E →L[ℝ] ℝ} {c : ℝ} {A : Set Pt} (mq : MeasurableSet Q)
    (ok : ∀ᵐ z ∂area Q, z ∈ A)
    (law : ∀ z ∈ A, ∀ t ∈ A, ∀ k : ℝ, t = z + k • v → L (f t) - L (f z) = c*k)
    {z : Pt} (hz : z ∈ Core Q σ) {k : ℝ} (hk : z + k • v ∈ Core Q σ) :
    L (blurred σ f (z + k • v)) - L (blurred σ f z) = c*k := by
  have gi (x : Pt) : Integrable (fun t => kernel σ t • f (x-t)) :=
    (kcp σ).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (kreg σ).continuous hi.locallyIntegrable x
  have rep (x : Pt) : L (blurred σ f x) = ∫ t, L (kernel σ t • f (x-t)) :=
    (L.integral_comp_comm (gi x)).symm
  have sh (x : Pt) : ∀ᵐ t : Pt ∂volume, x-t ∈ Q → x-t ∈ A := by
    simp only [sub_eq_add_neg]
    exact ((quasiMeasurePreserving_add_left volume x).comp
      (quasiMeasurePreserving_neg volume)).ae ((ae_restrict_iff' mq).mp ok)
  rw [rep,rep,←integral_sub (L.integrable_comp (gi _)) (L.integrable_comp (gi _))]
  calc
    _ = ∫ t, kernel σ t * (c*k) := by
      apply integral_congr_ae
      filter_upwards [sh z,sh (z+k • v)] with t hz' hk'
      simp only [map_smul,smul_eq_mul,← mul_sub]
      by_cases h : kernel σ t = 0
      · rw [h,zero_mul,zero_mul]
      have st : ‖t‖ < σ.rOut := by
        have s : t ∈ Function.support (σ.normed volume) := h
        rwa [σ.support_normed_eq,mem_ball,dist_zero_right] at s
      have incl (x : Pt) (hx : x ∈ Core Q σ) : x-t ∈ Q := by
        apply (show closedBall x σ.rOut ⊆ Q from interior_subset hx)
        rw [mem_closedBall,dist_eq_norm_sub',sub_sub_cancel]
        exact st.le
      rw [law _ (hz' (incl z hz)) _ (hk' (incl _ hk)) k (by abel)]
    _ = _ := by rw [integral_mul_const,kernel,σ.integral_normed,one_mul]

theorem blur_flat {σ : Bump} {f : Pt → E} (hi : Integrable f)
    {v : Pt} {L : E →L[ℝ] ℝ} {c : ℝ} {A : Set Pt} (mq : MeasurableSet Q)
    (ok : ∀ᵐ z ∂area Q, z ∈ A)
    (law : ∀ z ∈ A, ∀ t ∈ A, ∀ k : ℝ, t = z + k • v → L (f t) - L (f z) = c*k)
    {z : Pt} (hz : z ∈ Core Q σ) :
    L (fderiv ℝ (blurred σ f) z v) = c := by
  let γ (k : ℝ) := z + k • v
  have lin : HasDerivAt γ v 0 := line 0
  have zz : γ 0 = z := by simp [γ]
  have m := ((blur_smooth σ hi).differentiable (by norm_num) _).hasFDerivAt
    |>.comp_hasDerivAt 0 lin
  have a := (L.hasFDerivAt.comp_hasDerivAt 0 m).sub_const (L (blurred σ f z))
  rw [←zz] at hz
  have d := ((hasDerivAt_id' (0:ℝ)).const_mul c)
  rw [mul_one] at d
  have b := d.congr_of_eventuallyEq (f₁ := fun t =>
    L (blurred σ f (γ t)) - L (blurred σ f z)) (by
      filter_upwards [lin.continuousAt.eventually (isOpen_interior.eventually_mem hz)] with t ht
      rw [zz] at hz
      exact blur_step hi mq ok law hz ht)
  simpa only [zz] using a.unique b

end Mom101.Escape
