import RectInverse101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}

namespace Pool
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  {L : Pool A Φ} {C : Chart Φ z} {r : ℕ → ℝ}

/-- A single unscaled physical equation, fixed before the zoom.
The inverse may be constructed by Pool.inverse. -/
structure Equation (L : Pool A Φ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] where
  F : C(A,W →L[ℝ] ℝ)
  U : C(A,ℝ)
  V : C(A,ℝ)
  G : Pt → W
  ψ : Pt → Pt
  gm : Measurable G
  pm : Measurable ψ
  ym : Measurable L.y
  coord : ∀ᵐ i ∂L.μ, ψ (L.Γ i) = move (L.x i.1) (L.y i.1) (L.s i.1 i.2)
  eq : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1

/-- A sequence of continuous fits, constant after the label projection
on each physical line. The degenerate homogeneous normalization U=0
does not require H to dominate the tangent scale. -/
structure Fit (E : Equation L W) (C : Chart Φ z) (r : ℕ → ℝ) where
  poly : ℕ → C(Pt,W)
  H : ℕ → ℝ
  c : ℕ → ℝ
  pos : ∀ n, 0 < H n
  cap : ∀ n, |c n| ≤ 1
  scales : ∀ n a, C.h (r n) * E.U a / H n = c n * E.U a
  along : ∀ n a s, E.F a (poly n (move (L.x a) (L.y a) s)) =
    E.F a (poly n (move (L.x a) (L.y a) 0))

namespace Fit
variable {E : Equation L W} (T : Fit E C r)

def residual (n : ℕ) (w : Pt) := E.G w - T.poly n (E.ψ w)

def scaled (o : Pt) (n : ℕ) (x : Pt) :=
  (T.H n)⁻¹ • T.residual n (z + r n • (x-o))

omit [CompactSpace A] [Nonempty A] [SecondCountableTopology A] [BorelSpace A] in
theorem mr (n : ℕ) : Measurable (T.residual n) :=
  E.gm.sub ((T.poly n).continuous.measurable.comp E.pm)

omit [CompactSpace A] [Nonempty A] [SecondCountableTopology A] [BorelSpace A] in
theorem ms (o : Pt) (n : ℕ) : Measurable (T.scaled o n) := by
  have h : Measurable (fun x : Pt => z + r n • (x-o)) := by fun_prop
  exact measurable_const.smul ((T.mr n).comp h)

def redraw : Redraw A C r where
  U := E.U
  raw n p := E.F p.1 (T.residual n p.2)
  declared n a := E.V a - E.F a (T.poly n (move (L.x a) (L.y a) 0))
  um := E.U.continuous.measurable
  rm n := by
    have c : Continuous (fun p : A × W => E.F p.1 p.2) :=
      (E.F.continuous.comp continuous_fst).clm_apply continuous_snd
    exact c.measurable.comp (measurable_fst.prodMk ((T.mr n).comp measurable_snd))
  dm n := by
    have h : Measurable (fun a => move (L.x a) (L.y a) 0) :=
      measurable_const.prodMk (E.ym.sub (measurable_const.mul L.x.continuous.measurable))
    have c : Continuous (fun p : A × W => E.F p.1 p.2) :=
      (E.F.continuous.comp continuous_fst).clm_apply continuous_snd
    exact E.V.continuous.measurable.sub
      (c.measurable.comp (measurable_id.prodMk ((T.poly n).continuous.measurable.comp h)))
  H := T.H
  hH := T.pos
  K := ‖E.U‖
  kp := norm_nonneg _
  cap n a := by
    have e := congrArg abs (T.scales n a)
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (T.pos n)] at e
    rw [mul_comm,← div_le_iff₀ (T.pos n),e]
    exact (mul_le_of_le_one_left (abs_nonneg _) (T.cap n)).trans (E.U.norm_coe_le_norm a)

theorem valid (n : ℕ) : ∀ᵐ i ∂law L.fiber.ν, L.fiber.θ i ≠ 0 → T.redraw.valid L.fiber n i := by
  apply L.retained
  filter_upwards [E.eq,E.coord,L.realized] with i e p h
  refine ⟨_,h,?_⟩
  change E.F i.1 (E.G (L.Γ i) - T.poly n (E.ψ (L.Γ i))) =
    E.V i.1 - E.F i.1 (T.poly n (move (L.x i.1) (L.y i.1) 0)) -
      L.s i.1 i.2 * E.U i.1
  rw [map_sub,e,p,T.along]
  ring

omit [SecondCountableTopology A] [Nonempty A] in
theorem read (o : Pt) (n : ℕ) (x : Pt) (a : A) :
    T.redraw.raw n (a,z + r n • (x-o)) / T.redraw.H n = E.F a (T.scaled o n x) := by
  rw [scaled,map_smul,smul_eq_mul,← div_eq_inv_mul]
  rfl

end Fit
end Pool
end Sight
end
end Rect101.Shift.Cut
