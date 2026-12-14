import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology
noncomputable section

namespace Mom101

variable {X : Type*} [TopologicalSpace X]

abbrev Test (X : Type*) [TopologicalSpace X] := C(X, ℝ)

/-- A pair of scalar components of the oriented tangent. -/
structure Frame (X : Type*) [TopologicalSpace X] where
  u : Test X
  v : Test X
  bd : ∀ a b, (u a * v b - v a * u b)^2 ≤ 1

variable (R : Frame X)

def tensor (f g : Test X) : Test (X × X) :=
  ⟨fun p => f p.1 * g p.2,
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

def Frame.det (R : Frame X) : Test (X × X) :=
  tensor R.u R.v - tensor R.v R.u

def Frame.cut (R : Frame X) : Test (X × X) := 1 - R.det * R.det

lemma Frame.cut_apply (p : X × X) :
    R.cut p = 1 - (R.u p.1 * R.v p.2 - R.v p.1 * R.u p.2)^2 := by
  simp only [Frame.cut, ContinuousMap.one_apply, ContinuousMap.mul_apply, Frame.det, ContinuousMap.sub_apply, tensor, ContinuousMap.coe_mk, sq]

lemma Frame.cut_mem (p : X × X) : R.cut p ∈ Set.Icc (0:ℝ) 1 := by
  rw [R.cut_apply]
  exact ⟨sub_nonneg.mpr (R.bd _ _), sub_le_self _ (sq_nonneg _)⟩

lemma Frame.factor (f g : Test X) :
    R.det * tensor f g = tensor (R.u*f) (R.v*g) - tensor (R.v*f) (R.u*g) := by
  ext p
  simp only [Frame.det, ContinuousMap.sub_apply, tensor, ContinuousMap.coe_mk,
    ContinuousMap.mul_apply]
  ring

/-- Closure under subtraction suffices. No polynomial density theorem is needed. -/
lemma Frame.expand {P : Test (X × X) → Prop}
    (sub : ∀ a b, P a → P b → P (a-b))
    {A : Test X → Prop} (hu : ∀ a, A a → A (R.u*a)) (hv : ∀ a, A a → A (R.v*a))
    (base : ∀ f g, A f → A g → P (tensor f g))
    (n : ℕ) (f g : Test X) (hf : A f) (hg : A g) :
    P (R.cut ^ n * tensor f g) := by
  induction n generalizing f g with
  | zero => simpa using base f g hf hg
  | succ n ih =>
    have step (a b : Test X) (ha : A a) (hb : A b) :
        P (R.cut ^ n * (R.det * tensor a b)) := by
      rw [R.factor, mul_sub]
      exact sub _ _ (ih _ _ (hu _ ha) (hv _ hb)) (ih _ _ (hv _ ha) (hu _ hb))
    rw [pow_succ, mul_assoc]
    have hfct : R.cut * tensor f g = tensor f g -
        (R.det * tensor (R.u*f) (R.v*g) - R.det * tensor (R.v*f) (R.u*g)) := by
      rw [← mul_sub, ← R.factor]
      unfold Frame.cut
      ring
    rw [hfct, mul_sub, mul_sub]
    exact sub _ _ (ih f g hf hg)
      (sub _ _ (step _ _ (hu _ hf) (hv _ hg)) (step _ _ (hv _ hf) (hu _ hg)))

lemma Frame.poly_det {P : Test (X × X) → Prop}
    (sub : ∀ a b, P a → P b → P (a-b))
    (base : ∀ f g, P (R.det * tensor f g))
    (n : ℕ) (f g : Test X) :
    P (R.cut ^ n * (R.det * tensor f g)) := by
  have hp := R.expand (P := fun t => P (R.det * t))
    (fun a b ha hb => by rw [mul_sub]; exact sub _ _ ha hb)
    (A := fun _ => True) (fun _ h => h) (fun _ h => h)
    (fun a b _ _ => base a b) n f g trivial trivial
  rwa [mul_left_comm] at hp

lemma Frame.remove {P : Test (X × X) → Prop}
    (sub : ∀ a b, P a → P b → P (a-b))
    (zero : P 0) (base : ∀ f g, P (R.det * tensor f g))
    (n : ℕ) (f g : Test X) :
    P (tensor f g - R.cut ^ n * tensor f g) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    have h := R.poly_det sub base n (R.u*f) (R.v*g)
    have k := R.poly_det sub base n (R.v*f) (R.u*g)
    have e : tensor f g - R.cut ^ (n + 1) * tensor f g =
        (tensor f g - R.cut ^ n * tensor f g) -
        (R.cut ^ n * (R.det * tensor (R.v*f) (R.u*g)) -
          R.cut ^ n * (R.det * tensor (R.u*f) (R.v*g))) := by
      rw [← neg_sub (R.cut ^ n * (R.det * tensor (R.u * f) (R.v * g))),
        ← mul_sub, ← mul_sub, ← R.factor, pow_succ]
      unfold Frame.cut
      ring
    rw [e]
    exact sub _ _ ih (sub _ _ k h)

lemma cint {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m] (t : Test Y) :
    Integrable t m :=
  t.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem Frame.kernel_small (β : Measure X) [IsFiniteMeasure β]
    (h : ∀ᵐ p ∂β.prod β, R.det p ≠ 0) :
    Tendsto (fun n : ℕ => ∫ p, (R.cut ^ n) p ∂β.prod β) atTop (𝓝 0) := by
  have z : (∫ _p, (0:ℝ) ∂β.prod β) = 0 := by simp
  rw [← z]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (R.cut ^ n).continuous.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, ContinuousMap.pow_apply, abs_of_nonneg (pow_nonneg (R.cut_mem p).1 n)]
    exact pow_le_one₀ (R.cut_mem p).1 (R.cut_mem p).2
  · filter_upwards [h] with p hp
    simp only [ContinuousMap.pow_apply]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (R.cut_mem p).1
    change 1 - R.det p * R.det p < 1
    exact sub_lt_self _ (mul_self_pos.mpr hp)

theorem Frame.off_diag (β : Measure X) [IsFiniteMeasure β] (x : Test X)
    (diffuse : ∀ t : ℝ, β {a | x a = t} = 0)
    (transverse : ∀ a b, x a ≠ x b → R.det (a,b) ≠ 0) :
    ∀ᵐ p ∂β.prod β, R.det p ≠ 0 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun a => ?_)
  · exact (measurableSet_eq_fun R.det.continuous.measurable measurable_const).compl
  · have h : ∀ᵐ b ∂β, x b ≠ x a := by simpa only [ae_iff,not_ne_iff] using diffuse (x a)
    exact h.mono fun b hb => transverse a b (Ne.symm hb)

variable [CompactSpace X]

theorem Frame.peel (ρ : Measure (X × X)) [IsFiniteMeasure ρ]
    (h : ∀ᵐ p ∂ρ, R.det p ≠ 0) (t : Test (X × X)) :
    Tendsto (fun n : ℕ => ∫ p, (t - R.cut ^ n * t) p ∂ρ) atTop (𝓝 (∫ p, t p ∂ρ)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => ‖t p‖)
  · exact fun n => (t - R.cut ^ n * t).continuous.aestronglyMeasurable
  · exact (cint ρ t).norm
  · intro n
    refine Eventually.of_forall fun p => ?_
    simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ← one_sub_mul, ContinuousMap.one_apply, norm_mul, Real.norm_eq_abs]
    have hh := R.cut_mem p
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hh.1 hh.2))]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (pow_nonneg hh.1 _))
  · filter_upwards [h] with p hp
    have a : R.cut p < 1 := by
      change 1 - R.det p * R.det p < 1
      exact sub_lt_self _ (mul_self_pos.mpr hp)
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one (R.cut_mem p).1 a
    simpa only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      zero_mul, sub_zero] using tendsto_const_nhds (x := t p) |>.sub (l.mul_const (t p))

theorem Frame.fiber (ρ σ : Measure (X × X)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hρ : ∀ᵐ p ∂ρ, R.det p ≠ 0) (hσ : ∀ᵐ p ∂σ, R.det p ≠ 0)
    (hid : ∀ f g : Test X, (∫ p, (R.det * tensor f g) p ∂ρ) =
      ∫ p, (R.det * tensor f g) p ∂σ)
    (f g : Test X) :
    (∫ p, (tensor f g) p ∂ρ) = ∫ p, (tensor f g) p ∂σ := by
  have h (n : ℕ) : (∫ p, (tensor f g - R.cut ^ n * tensor f g) p ∂ρ) =
        ∫ p, (tensor f g - R.cut ^ n * tensor f g) p ∂σ := by
    refine R.remove (P := fun a => (∫ p, a p ∂ρ) = ∫ p, a p ∂σ) ?_ ?_ hid n f g
    · intro a b ha hb
      simp only [ContinuousMap.sub_apply, integral_sub (cint ρ a) (cint ρ b),
        integral_sub (cint σ a) (cint σ b), ha, hb]
    · simp
  exact tendsto_nhds_unique (R.peel ρ hρ (tensor f g))
    ((R.peel σ hσ (tensor f g)).congr (fun n => (h n).symm))

end Mom101

