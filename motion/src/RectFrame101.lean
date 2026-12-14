import RectQuantile101
import MomentEndpoint101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight

open Motion Graph
/-- Distinct horizontal coordinates give non-collinear directions
under an invertible tangent map, even after normalization. -/
theorem slope_inj (M : Pt ≃L[ℝ] Pt) {x y : ℝ}
    (eq : (ray M x).1 * (ray M y).2 = (ray M x).2 * (ray M y).1) : x = y := by
  have step (a b : ℝ) (ha : a ≠ 0) (e : a • ray M y = b • ray M x) : x = y := by
    have u := congrArg M e
    simp only [ray,map_smul,ContinuousLinearEquiv.apply_symm_apply] at u
    rw [smul_smul,smul_smul] at u
    have u1 := congrArg Prod.fst u
    have u2 := congrArg Prod.snd u
    simp only [axis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,mul_neg,neg_inj] at u1 u2
    rw [← u1] at u2
    exact (mul_left_cancel₀ (mul_ne_zero ha (inv_ne_zero (norm_ne_zero_iff.mpr
      (ray_ne M y)))) u2).symm
  by_cases h : (ray M x).1 = 0
  · have hn : (ray M x).2 ≠ 0 := by
      intro t
      have q : ray M x = 0 := Prod.ext h t
      have i := ray_norm M x
      rw [q,norm_zero] at i
      exact zero_ne_one i
    apply step _ (ray M y).2 hn
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> nlinarith
  · apply step _ (ray M y).1 h
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> nlinarith

theorem cross_bound (a b : Pt) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a.1 / 2 * (b.2 / 2) - a.2 / 2 * (b.1 / 2))^2 ≤ 1 := by
  have one : |a.1 * b.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ((norm_fst_le a).trans_eq ha) ((norm_snd_le b).trans_eq hb)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have two : |a.2 * b.1| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ((norm_snd_le a).trans_eq ha) ((norm_fst_le b).trans_eq hb)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ?_)
  obtain ⟨h,k⟩ := abs_le.mp one
  obtain ⟨i,j⟩ := abs_le.mp two
  constructor <;> linarith


namespace Physical
variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MetricSpace J] [MeasurableSpace J] [BorelSpace J] [CompactSpace J]
  {P : Fiber A J} {Φ : Pt → Pt} {z : Pt}
  (E : Physical P Φ) (C : Chart Φ z)
def ux : C(A,ℝ) :=
  ⟨fun a => (ray C.M (E.x a)).1 / 2,
   ((ray_cont C.M).comp E.x.continuous).fst.div_const 2⟩
def vy : C(A,ℝ) :=
  ⟨fun a => (ray C.M (E.x a)).2 / 2,
   ((ray_cont C.M).comp E.x.continuous).snd.div_const 2⟩

def frame : Mom101.Frame (A × I) where
  u := (E.ux C).comp ContinuousMap.fst
  v := (E.vy C).comp ContinuousMap.fst
  bd _ _ := cross_bound _ _ (ray_norm _ _) (ray_norm _ _)

omit [CompactSpace A] [CompactSpace J] [BorelSpace A] [BorelSpace J] in
theorem transverse (i j : A × I) (n : E.x i.1 ≠ E.x j.1) :
    (E.frame C).det (i,j) ≠ 0 := by
  intro h
  change (ray C.M (E.x i.1)).1 / 2 * ((ray C.M (E.x j.1)).2 / 2) -
    (ray C.M (E.x i.1)).2 / 2 * ((ray C.M (E.x j.1)).1 / 2) = 0 at h
  exact n (slope_inj C.M (by linarith))

variable [Nonempty A] [SecondCountableTopology J]
omit [Nonempty A] in
theorem represented :
    ∀ᵐ z ∂volume, ∀ C : Chart Φ z, ∀ {o : Pt} {Ω : Set Pt},
      MeasurableSet Ω → Ω ⊆ Metric.closedBall o 1 →
      ∀ {r : ℕ → ℝ} (hr : ∀ n, 0 < r n), Tendsto r atTop (𝓝 0) →
      ∀ R : Redraw A C r,
        (∀ n, ∀ᵐ i ∂law P.ν, P.θ i ≠ 0 → R.valid P n i) →
      ∀ Q : Set Pt, ∀ f g, ∃ D : ℝ, 0 ≤ D ∧
        Mom101.price (E.frame C) (E.B * P.K) D f ∧
        Mom101.price (E.frame C) (E.B * P.K) D g ∧
        Nonempty (Mom101.Presented Ω Q (E.frame C) (E.kernel R o hr) D f) ∧
        Nonempty (Mom101.Presented Ω Q (E.frame C) (E.kernel R o hr) D g) := by
  filter_upwards [E.present] with w hw
  intro C o Ω mΩ sub s hr sr R val Q f g
  let scale := fun b : C(A × I,ℝ) => (1/2:ℝ) • b
  let cost := fun b : C(A × I,ℝ) =>
    max ‖scale b‖ (max ‖(E.frame C).u*b‖ ‖(E.frame C).v*b‖)
  let L := max E.B (max (cost f) (cost g))
  have hL : E.B ≤ L := le_max_left _ _
  have nn := P.hk.trans (E.cap.trans hL)
  have one : ∀ b, cost b ≤ L → Mom101.price (E.frame C) (E.B * P.K) (L*L*P.K) b ∧
      Nonempty (Mom101.Presented Ω Q (E.frame C) (E.kernel R o hr) (L*L*P.K) b) := by
    intro b bound
    obtain ⟨cs,cb⟩ := max_le_iff.mp bound
    obtain ⟨cu,cv⟩ := max_le_iff.mp cb
    constructor
    · constructor
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hL cu (norm_nonneg _) nn) P.hk
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hL cv (norm_nonneg _) nn) P.hk
    obtain ⟨D,e,t,x,y⟩ := hw C mΩ sub hr sr R val L hL (scale b) cs
    refine ⟨D,e,t,fun j => Eventually.of_forall fun a => (x j a).trans ?_,
      fun j => Eventually.of_forall fun a => (y j a).trans ?_⟩
    · apply integral_congr_ae
      refine Eventually.of_forall fun i => ?_
      change (E.u C i) * (1/2 * b i) = E.u C i / 2 * b i
      ring
    · apply integral_congr_ae
      refine Eventually.of_forall fun i => ?_
      change (E.v C i) * (1/2 * b i) = E.v C i / 2 * b i
      ring
  obtain ⟨hf,hg⟩ := max_le_iff.mp (show max (cost f) (cost g) ≤ L from le_max_right _ _)
  exact ⟨_,mul_nonneg (mul_nonneg nn nn) P.hk,(one f hf).1,(one g hg).1,
    (one f hf).2,(one g hg).2⟩

end Physical
end Sight
end
end Rect101.Shift.Cut
