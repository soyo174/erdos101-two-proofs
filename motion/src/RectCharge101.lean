import RectPairs101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)
variable {σ τ : Measure A} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] {C m δ : ℝ}

def ratio (δ : ℝ) : ℝ := (D.K+δ+1)/δ

omit [BorelSpace A] in
theorem rp (dp : 0 < δ) : 0 < D.ratio δ := by unfold ratio; positivity

omit [BorelSpace A] in
private theorem shift_bound (dp : 0<δ) (a : A) {d e : ℝ}
    (h : δ*|d| ≤ |d*D.x a+e|) :
    |d|+|e| ≤ D.ratio δ * |d*D.x a+e| := by
  have w : |e| ≤ |d*D.x a+e|+|d| * D.K := by
    calc
      |e| = |(d*D.x a+e)-d*D.x a| := by ring_nf
      _ ≤ |d*D.x a+e|+|d*D.x a| := abs_sub .. 
      _ ≤ _ := by rw [abs_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.bound a) (abs_nonneg _))
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ dp]
  linarith only [mul_le_mul_of_nonneg_left w dp.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ (D.K:ℝ)+1 by positivity)]

private theorem charge (cp : 0<C) (dp : 0<δ) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (p q : Pt) (h : ∀ᵐ a ∂τ, δ*|q.1-p.1| ≤ |(q.1-p.1)*D.x a+(q.2-p.2)|) :
    |D.weight τ q - D.weight τ p| ≤ C*D.ratio δ*Dist.dist (D.rank q) (D.rank p) := by
  let d := q.1-p.1
  let e := q.2-p.2
  let r := |d|+|e|
  have hr : 0 ≤ r := by unfold r; positivity
  rcases hr.eq_or_lt with hz | hp
  · unfold r at hz
    have j : q = p := Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg e]) (abs_nonneg d))))
        (sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg d]) (abs_nonneg e))))
    rw [j]
    simp
  let f : Pt →L[ℝ] ℝ := d • ContinuousLinearMap.fst ℝ ℝ ℝ +
    e • ContinuousLinearMap.snd ℝ ℝ ℝ
  let v := fun a => (D.below q).indicator D.normal a - (D.below p).indicator D.normal a
  let b := fun a => (D.below q).indicator (1 : A → ℝ) a - (D.below p).indicator 1 a
  have iv : Integrable v D.ν := (D.ig.indicator (D.mbelow q)).sub (D.ig.indicator (D.mbelow p))
  have ib : Integrable b τ := ((integrable_const (1:ℝ)).indicator (D.mbelow q)).sub
    ((integrable_const (1:ℝ)).indicator (D.mbelow p))
  have fg : Integrable (fun a => f (v a)) D.ν := f.integrable_comp iv
  have eq (a : A) : f (v a) = |b a| * |d*D.x a+e| := by
    have fn : f (D.normal a) = d*D.x a+e := by simp [f,normal]
    simp only [v,b,map_sub]
    by_cases u : a ∈ D.below q <;> by_cases t : a ∈ D.below p <;>
      simp [Set.indicator,u,t,fn]
    · change D.y a < q.1*D.x a+q.2 at u
      change ¬D.y a < p.1*D.x a+p.2 at t
      exact (abs_of_nonneg (show 0≤d*D.x a+e by unfold d e; linarith)).symm
    change D.y a < p.1*D.x a+p.2 at t
    change ¬D.y a < q.1*D.x a+q.2 at u
    simpa using (abs_of_nonpos (show d*D.x a+e≤0 by unfold d e; linarith)).symm
  have bound : f (D.rank q-D.rank p) ≤ r * Dist.dist (D.rank q) (D.rank p) := by
    let w := D.rank q-D.rank p
    change d*w.1+e*w.2 ≤ _
    rw [dist_eq_norm]
    change _ ≤ (|d|+|e|)*‖w‖
    rw [add_mul]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using norm_fst_le w) (abs_nonneg _)
    apply (le_abs_self _).trans
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using norm_snd_le w) (abs_nonneg _)
  have aeq : ∫ a, b a ∂τ = D.weight τ q - D.weight τ p := by
    change (∫ a, (D.below q).indicator (fun _ => (1:ℝ)) a - (D.below p).indicator (fun _ => (1:ℝ)) a ∂τ) = τ.real (D.below q) - τ.real (D.below p)
    rw [integral_sub ((integrable_const (1:ℝ)).indicator (D.mbelow q))
      ((integrable_const (1:ℝ)).indicator (D.mbelow p))]
    exact congrArg₂ (· - ·) (integral_indicator_one (μ:=τ) (D.mbelow q)) (integral_indicator_one (μ:=τ) (D.mbelow p))
  have veq : ∫ a, v a ∂D.ν = D.rank q-D.rank p := by
    unfold v rank
    rw [integral_sub (D.ig.indicator (D.mbelow q)) (D.ig.indicator (D.mbelow p)),
      integral_indicator (D.mbelow q),integral_indicator (D.mbelow p)]
  have fg' : Integrable (fun a => f (v a)) (ENNReal.ofReal C • D.ν) :=
    fg.smul_measure ENNReal.ofReal_ne_top
  apply le_of_mul_le_mul_left _ hp
  rw [←aeq]
  calc
    r*|∫ a,b a ∂τ| ≤ r*(∫ a,|b a| ∂τ) := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hr
    _ ≤ D.ratio δ*(∫ a,f (v a) ∂τ) := by
      rw [←integral_const_mul,←integral_const_mul]
      apply integral_mono_ae (ib.abs.const_mul _) ((fg'.mono_measure db).const_mul _)
      filter_upwards [h] with a ha
      rw [eq, mul_left_comm (D.ratio δ),mul_comm r]
      exact mul_le_mul_of_nonneg_left (D.shift_bound dp a ha) (abs_nonneg _)
    _ ≤ D.ratio δ*(∫ a,f (v a) ∂(ENNReal.ofReal C • D.ν)) := by
      apply mul_le_mul_of_nonneg_left _ (D.rp dp).le
      apply integral_mono_measure db _ fg'
      exact ae_of_all _ fun a => by change 0 ≤ f (v a); rw [eq]; positivity
    _ ≤ _ := by
      rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal cp.le,
        f.integral_comp_comm iv, veq]
      linarith only [mul_le_mul_of_nonneg_left bound (mul_pos cp (D.rp dp)).le]

theorem tight (cp : 0<C) (dp : 0<δ) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) (p q : Pt) (l : p.1 ≤ q.1)
    (c : 0≤(q.1-p.1)*m+(q.2-p.2)) :
    |D.weight τ q-D.weight τ p| ≤ C*D.ratio δ*Dist.dist (D.rank q) (D.rank p) := by
  apply D.charge cp dp db p q
  filter_upwards [high] with a ha
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  apply le_trans _ (le_abs_self _)
  linarith only [c,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr l)]

private theorem sides (cp : 0<C) (dp : 0<δ)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b)
    (p q : Pt) (l : p.1≤q.1) :
    |D.weight σ q-D.weight σ p| ≤ C*D.ratio δ*Dist.dist (D.rank q) (D.rank p) ∨
    |D.weight τ q-D.weight τ p| ≤ C*D.ratio δ*Dist.dist (D.rank q) (D.rank p) := by
  rcases le_total 0 ((q.1-p.1)*m+(q.2-p.2)) with c|c
  · exact Or.inr (D.tight cp dp db high p q l c)
  left
  apply D.charge cp dp da p q
  filter_upwards [low] with a ha
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  apply le_trans _ (neg_le_abs _)
  linarith only [c,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr l)]

theorem either (cp : 0<C) (dp : 0<δ)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b)
    (p q : Pt) :
    |D.weight σ q-D.weight σ p| ≤ C*D.ratio δ*Dist.dist (D.rank q) (D.rank p) ∨
    |D.weight τ q-D.weight τ p| ≤ C*D.ratio δ*Dist.dist (D.rank q) (D.rank p) := by
  rcases le_total p.1 q.1 with e|e
  · exact D.sides cp dp da db low high p q e
  rw [dist_comm (D.rank q),abs_sub_comm (D.weight σ q),abs_sub_comm (D.weight τ q)]
  exact D.sides cp dp da db low high q p e
end
end Rect101.Shift.Cut.Sight.Cloud
