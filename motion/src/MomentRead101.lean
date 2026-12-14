import MomentCore101
import MomentWeak101

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section

namespace Mom101
variable {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Z]

/-- One-point law over the base. The integrability assumption is just
integrability of its own fibre square, not convergence of two-point laws. -/
structure Law (m : Measure Z) (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  atZ : Z → Measure X
  finite : ∀ z, IsFiniteMeasure (atZ z)
  ints : ∀ t : Test (X × X), Integrable
    (fun z => ∫ p, t p ∂(atZ z).prod (atZ z)) m

attribute [instance] Law.finite

namespace Law
variable {m : Measure Z}

def pick (L : Law m X) (f : Test X) (z : Z) := ∫ x, f x ∂L.atZ z

def sqRead (L : Law m X) (t : Test (X × X)) :=
  ∫ z, (∫ p, t p ∂(L.atZ z).prod (L.atZ z)) ∂m

lemma sqRead_tensor (L : Law m X) (f g : Test X) :
    L.sqRead (tensor f g) = ∫ z, L.pick f z * L.pick g z ∂m := by
  exact integral_congr_ae (Eventually.of_forall fun z =>
    integral_prod_mul (μ := L.atZ z) (ν := L.atZ z) f g)

@[simp] lemma sqRead_zero (L : Law m X) : L.sqRead 0 = 0 := by
  simp [sqRead]

variable [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

lemma sqRead_sub (L : Law m X) (f g : Test (X × X)) :
    L.sqRead (f - g) = L.sqRead f - L.sqRead g := by
  unfold sqRead
  rw [← integral_sub (L.ints f) (L.ints g)]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    integral_sub (cint ((L.atZ z).prod (L.atZ z)) f)
      (cint ((L.atZ z).prod (L.atZ z)) g))

lemma det_read (L : Law m X) (R : Frame X) (f g : Test X) :
    L.sqRead (R.det * tensor f g) =
      ∫ z, L.pick (R.u * f) z * L.pick (R.v * g) z -
           L.pick (R.v * f) z * L.pick (R.u * g) z ∂m := by
  have hi (a b : Test X) : Integrable (fun z => L.pick a z * L.pick b z) m := by
    apply (L.ints (tensor a b)).congr
    exact Eventually.of_forall fun z => integral_prod_mul (μ := L.atZ z) (ν := L.atZ z) a b
  rw [R.factor, L.sqRead_sub, L.sqRead_tensor, L.sqRead_tensor, integral_sub (hi _ _) (hi _ _)]

lemma sqRead_bound (L : Law m X) (R : Frame X) (t : Test (X × X)) (n : ℕ) :
    |L.sqRead (R.cut ^ n * t)| ≤ L.sqRead (R.cut ^ n) * ‖t‖ := by
  unfold sqRead
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (L.ints (R.cut ^ n * t)).abs ((L.ints (R.cut ^ n)).mul_const ‖t‖) ?_)
  refine Eventually.of_forall fun z => ?_
  let ρ := (L.atZ z).prod (L.atZ z)
  change |∫ p, (R.cut ^ n * t) p ∂ρ| ≤ (∫ p, (R.cut ^ n) p ∂ρ) * ‖t‖
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (cint ρ (R.cut ^ n * t)).abs ((cint ρ (R.cut ^ n)).mul_const ‖t‖) ?_)
  refine Eventually.of_forall fun p => ?_
  change |(R.cut ^ n * t) p| ≤ (R.cut ^ n) p * ‖t‖
  have hp : 0 ≤ (R.cut ^ n) p := by
    rw [ContinuousMap.pow_apply]
    exact pow_nonneg (R.cut_mem p).1 _
  rw [ContinuousMap.mul_apply, abs_mul, abs_of_nonneg hp, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (t.norm_coe_le_norm p) hp

theorem cut_small (L : Law m X) (R : Frame X)
    (h : ∀ᵐ z ∂m, ∀ᵐ p ∂(L.atZ z).prod (L.atZ z), R.det p ≠ 0) :
    Tendsto (fun n : ℕ => L.sqRead (R.cut ^ n)) atTop (𝓝 0) := by
  have z : (∫ _x, (0:ℝ) ∂m) = 0 := by simp
  rw [← z]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (L.ints (R.cut ^ n)).1)
    (L.ints 1) ?_ (h.mono (fun x d => R.kernel_small (L.atZ x) d))
  intro n
  refine Eventually.of_forall fun x => ?_
  let ρ := (L.atZ x).prod (L.atZ x)
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (cint ρ (R.cut ^ n)).abs (cint ρ 1) ?_)
  refine Eventually.of_forall fun y => ?_
  change |(R.cut ^ n) y| ≤ (1 : Test (X × X)) y
  rw [ContinuousMap.one_apply, ContinuousMap.pow_apply, abs_of_nonneg (pow_nonneg (R.cut_mem y).1 n)]
  exact pow_le_one₀ (R.cut_mem y).1 (R.cut_mem y).2

end Law
end Mom101

