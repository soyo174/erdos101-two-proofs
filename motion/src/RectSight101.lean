import RectAngle101
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight

def axis (x : ℝ) : Pt := (1,-x)
def move (x y s : ℝ) : Pt := (s,y-s*x)

def ray (M : Pt ≃L[ℝ] Pt) (x : ℝ) : Pt :=
  ‖M.symm (axis x)‖⁻¹ • M.symm (axis x)

theorem ray_ne (M : Pt ≃L[ℝ] Pt) (x : ℝ) : M.symm (axis x) ≠ 0 := by
  intro h
  have e : axis x = 0 := M.symm.injective (h.trans (map_zero _).symm)
  have z : (1:ℝ) = 0 := congrArg Prod.fst e
  exact one_ne_zero z

theorem ray_norm (M : Pt ≃L[ℝ] Pt) (x : ℝ) : ‖ray M x‖ = 1 := by
  rw [ray,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr (ray_ne _ _))]

theorem ray_cont (M : Pt ≃L[ℝ] Pt) : Continuous (ray M) := by
  have b : Continuous (fun x => M.symm (axis x)) :=
    M.symm.continuous.comp (show Continuous axis by unfold axis; fun_prop)
  exact (b.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (ray_ne M x))).smul b

structure Chart (Φ : Pt → Pt) (z : Pt) where
  p : Pt
  M : Pt ≃L[ℝ] Pt
  h : ℝ → ℝ
  pos : ∀ᶠ r in 𝓝[>] 0, 0 < h r
  small : Tendsto h (𝓝[>] 0) (𝓝 0)
  approx : ∀ R ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] 0, ∀ q,
    ‖Φ q-z‖ ≤ R*r → ‖(h r)⁻¹ • (q-p) - M (r⁻¹ • (Φ q-z))‖ ≤ ε

variable {Φ : Pt → Pt} {z : Pt}
theorem anchor (C : Chart Φ z) {q : Pt} (eq : Φ q = z) : q = C.p := by
  by_contra bad
  have b : 0 < ‖q-C.p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr bad)
  obtain ⟨r,p,u,v⟩ := (C.pos.and ((C.approx 0 1 one_pos).and
    (C.small.eventually (gt_mem_nhds b)))).exists
  specialize u q (by simp [eq])
  rw [eq,sub_self,smul_zero,map_zero,sub_zero,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ p, mul_one] at u
  exact (not_lt_of_ge u) v

theorem line {γ : ℝ → Pt} {v : Pt} {t x : ℝ} {s : ℝ → ℝ} (C : Chart Φ (γ t))
    (ht : t ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt γ v t) (y : ℝ)
    (mon : MonotoneOn s (Ioo 0 1))
    (eq : ∀ u ∈ Ioo (0:ℝ) 1, Φ (move x y (s u)) = γ u) :
    ‖v‖ • ray C.M x = v := by
  let D (r : ℝ) := (C.h r)⁻¹ • (move x y (s (t+r))-C.p)
  have sl := hd.tendsto_slope_zero_right
  have tt : Tendsto (fun r : ℝ => t+r) (𝓝[>] 0) (𝓝 t) := by
    simpa using ((tendsto_const_nhds (x := t)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)))
  have in0 := tt.eventually (isOpen_Ioo.mem_nhds ht)
  have cv : Tendsto D (𝓝[>] 0) (𝓝 (C.M v)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have b := C.M.continuous.continuousAt.tendsto.comp sl
    filter_upwards [self_mem_nhdsWithin,in0,
      sl.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖)),
      (Metric.tendsto_nhds.mp b (ε/2) (half_pos ep)), C.approx (‖v‖+1) (ε/2) (half_pos ep)]
      with r hr u w n a
    have rp : 0 < r := hr
    specialize a (move x y (s (t+r))) (by
      rw [eq _ u,mul_comm]
      have w' : ‖r⁻¹ • (γ (t+r)-γ t)‖ ≤ ‖v‖+1 := w.le
      rwa [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ rp] at w')
    rw [eq _ u] at a
    refine (dist_triangle (D r) (C.M (r⁻¹ • (γ (t+r)-γ t))) (C.M v)).trans_lt ?_
    rw [dist_eq_norm (D r)]
    exact (add_lt_add_of_le_of_lt a n).trans_eq (add_halves _)
  have at0 := anchor C (eq _ ht)
  have xp : 0 ≤ (C.M v).1 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds cv.fst_nhds
    filter_upwards [self_mem_nhdsWithin,in0,C.pos] with r hr u b
    have rp : 0 < r := hr
    change 0 ≤ (D r).1
    unfold D
    rw [← at0]
    exact mul_nonneg (inv_nonneg.mpr b.le) (sub_nonneg.mpr (mon ht u (by linarith)))
  have rep : C.M v = (C.M v).1 • axis x := by
    refine tendsto_nhds_unique cv
      ((cv.fst_nhds.smul_const (axis x)).congr' (Eventually.of_forall ?_))
    intro r
    unfold D
    rw [← at0]
    ext <;> simp [move,axis]; ring
  have e : v = (C.M v).1 • C.M.symm (axis x) := by
    apply C.M.injective
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
    exact rep
  have n := congrArg norm e
  rw [norm_smul,Real.norm_of_nonneg xp] at n
  rw [ray,n,smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ray_ne _ _)),mul_one]
  exact e.symm
end Sight
end
end Rect101.Shift.Cut
