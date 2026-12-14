import RectSheet101

/- A local square error, a local first-order boundary error and two
uniformly small residuals. The scale index and the mesh index are distinct. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

structure Plan (Ω : Set Pt) (C : ℝ) (μ τ : ℕ → Measure Pt) (z : Pt) (r : ℕ → ℝ) where
  family : ℕ → ℕ → Leaf Ω C
  sameX : ∀ k n, (family k n).X = (family 0 n).X
  sameY : ∀ k n, (family k n).Y = (family 0 n).Y
  A : ℝ
  B : ℝ
  δ : ℕ → ℝ
  ε : ℕ → ℝ
  hb : 0 ≤ B
  hd : ∀ n, 0 ≤ δ n
  hr : ∀ n, 0 < r n
  sd : Tendsto δ atTop (𝓝 0)
  se : Tendsto ε atTop (𝓝 0)
  c : ∀ k n, Calibration (family k n) (r n) B (δ n)
  hM : ∀ k n, r n * (family k n).s.M ≤ 2*B*B
  mass : ∀ k n, (∫ i, (c k n).θ i ∂(family k n).window) ≤ A * r n^2
  dir : ∀ k n, (∫ i, (c k n).discrepancy i ∂(family k n).window) ≤ ε n * r n^2
  cut : ∀ k n, (∫ i, (c k n).partition i ∂(family k n).window) ≤
    (μ k).real (Metric.closedBall z (r n))
  ends : ∀ k n, (family k n).s.m.real ((family k n).s.P ⁻¹' Ω) +
    (family k n).s.m.real ((family k n).s.Q ⁻¹' Ω) ≤
    (τ k).real (Metric.closedBall z (r n))

variable {Ω : Set Pt} {C : ℝ} {μ τ : ℕ → Measure Pt} {z : Pt} {r : ℕ → ℝ}

def Plan.sheet (P : Plan Ω C μ τ z r) : Sheet μ τ z r P.family where
  M := 2*P.B*P.B
  extra n := 2*(P.B*P.ε n+P.B*P.δ n*P.A)
  small := by
    simpa using (((P.se.const_mul P.B).add ((P.sd.const_mul P.B).mul_const P.A)).const_mul (2:ℝ))
  cost k n := by
    have e := mul_le_mul_of_nonneg_left (P.dir k n) P.hb
    have a := mul_le_mul_of_nonneg_left (P.mass k n) (mul_nonneg P.hb (P.hd n))
    have c := mul_le_mul_of_nonneg_left (P.cut k n) (mul_self_nonneg P.B)
    have L : (P.family k n).loss ≤
        2*(P.B*P.ε n + P.B*P.δ n*P.A)+
        2*P.B*P.B*((μ k).real (Metric.closedBall z (r n)) / r n^2) := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos (P.hr n))
      rw [mul_add,← mul_assoc (r n ^ 2) (2*P.B*P.B),mul_comm (r n^2) (2*P.B*P.B),
        mul_assoc (2*P.B*P.B),mul_div_cancel₀ _ (sq_pos_of_pos (P.hr n)).ne']
      linarith only [(P.c k n).bound,e,a,c]
    have t := mul_le_mul_of_nonneg_left (P.ends k n) (P.family k n).s.pos
    have u := mul_le_mul_of_nonneg_right (P.hM k n)
      (show 0 ≤ (τ k).real (Metric.closedBall z (r n)) from measureReal_nonneg)
    have T : (P.family k n).tips ≤
        2*P.B*P.B*((τ k).real (Metric.closedBall z (r n))/r n) := by
      refine t.trans ?_
      rw [← mul_div_assoc,le_div_iff₀ (P.hr n)]
      linarith only [u]
    rw [mul_add (2*P.B*P.B),←add_assoc]
    exact add_le_add L T
end
end Rect101.Shift
#print axioms Rect101.Shift.Plan.sheet
