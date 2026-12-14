import RectCenter101

/- Restored for the incidence chart route: a comparison between two
weighted streams. No finiteness assumption on the ambient clock. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section
variable {Ω : Set Pt} {C r B δ : ℝ}

abbrev Leaf.window (F : Leaf Ω C) := F.s.law.restrict (F.s.foot ⁻¹' Ω)

structure Calibration (F : Leaf Ω C) (r B δ : ℝ) where
  θ : F.s.ι × ℝ → ℝ
  θ' : F.s.ι × ℝ → ℝ
  V : F.s.ι × ℝ → Pt
  D : F.s.ι × ℝ → Pt
  a : F.s.ι × ℝ → ℝ
  b : F.s.ι × ℝ → ℝ
  mass : Integrable θ F.window
  dir : Integrable (fun i => θ i * ‖D i - V i‖) F.window
  cut : Integrable (fun i => |θ i - θ' i|) F.window
  good : ∀ᵐ i ∂F.window, 0 ≤ θ i ∧ |a i| ≤ B ∧ |b i| ≤ B ∧ ‖V i‖ ≤ B ∧
    |a i - b i| ≤ δ ∧ r^2 * F.p i = θ i * a i * (D i).1 ∧
    r^2 * F.q i = θ i * a i * (D i).2 ∧
    r^2 * F.s.vx i = θ' i * b i * (V i).1 ∧
    r^2 * F.s.vy i = θ' i * b i * (V i).2

namespace Calibration
variable {F : Leaf Ω C} (c : Calibration F r B δ)

def discrepancy (i : F.s.ι × ℝ) := c.θ i * ‖c.D i - c.V i‖
def partition (i : F.s.ι × ℝ) := |c.θ i - c.θ' i|

private theorem one {t u a b d v z p q : ℝ}
    (ht : 0 ≤ t) (ha : |a| ≤ B) (hb : |b| ≤ B) (hv : |v| ≤ B)
    (he : |a-b| ≤ δ) (hz : |d-v| ≤ z)
    (hp : r^2*p=t*a*d) (hq : r^2*q=u*b*v) :
    r^2*|p-q| ≤ B*(t*z) + B*δ*t + B*B*|t-u| := by
  have b0 := (abs_nonneg b).trans hb
  rw [←abs_of_nonneg (sq_nonneg r), ←abs_mul, mul_sub, hp, hq]
  rw [show t*a*d-u*b*v=a*(t*(d-v))+v*(a-b)*t+b*v*(t-u) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    apply add_le_add
    · rw [abs_mul,abs_mul,abs_of_nonneg ht]
      exact mul_le_mul ha (mul_le_mul_of_nonneg_left hz ht)
        (mul_nonneg ht (abs_nonneg _)) b0
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hv he (abs_nonneg _) b0) ht
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hb hv (abs_nonneg _) b0) (abs_nonneg _)

theorem bound : r^2*F.loss ≤ 2*(B*(∫ i, c.discrepancy i ∂F.window) +
    B*δ*(∫ i, c.θ i ∂F.window) + B*B*(∫ i, c.partition i ∂F.window)) := by
  have a : Integrable (fun i => B*c.discrepancy i) F.window := c.dir.const_mul _
  have b : Integrable (fun i => B*δ*c.θ i) F.window := c.mass.const_mul _
  have f : Integrable (fun i => B*B*c.partition i) F.window := c.cut.const_mul _
  change r^2*(∫ i, F.gap i ∂F.window) ≤ _
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add a b,←integral_add (show Integrable (fun i=>B*c.discrepancy i+B*δ*c.θ i) F.window from a.add b) f,←integral_const_mul]
  apply integral_mono_ae (F.gap_int.integrableOn.const_mul _) (((a.add b).add f).const_mul _)
  filter_upwards [c.good] with i gi
  obtain ⟨t,h,j,v,e,p,q,u,w⟩ := gi
  have vx : |(c.V i).1| ≤ B := by simpa [Real.norm_eq_abs] using (norm_fst_le (c.V i)).trans v
  have vy : |(c.V i).2| ≤ B := by simpa [Real.norm_eq_abs] using (norm_snd_le (c.V i)).trans v
  have dx : |(c.D i).1-(c.V i).1| ≤ ‖c.D i-c.V i‖ := by simpa using norm_fst_le (c.D i - c.V i)
  have dy : |(c.D i).2-(c.V i).2| ≤ ‖c.D i-c.V i‖ := by simpa using norm_snd_le (c.D i - c.V i)
  unfold Leaf.gap discrepancy partition
  simp only [Pi.add_apply]
  linarith only [one t h j vx e dx p u,one t h j vy e dy q w]
end Calibration

structure Sheet
    (μ τ : ℕ → Measure Pt) (z : Pt) (r : ℕ → ℝ)
    (f : ℕ → ℕ → Leaf Ω C) where
  M : ℝ
  extra : ℕ → ℝ
  small : Tendsto extra atTop (𝓝 0)
  cost : ∀ k n, (f k n).loss+(f k n).tips ≤ extra n + M *
    ((μ k).real (Metric.closedBall z (r n)) / (r n)^2 +
     (τ k).real (Metric.closedBall z (r n)) / r n)
end
end Rect101.Shift
