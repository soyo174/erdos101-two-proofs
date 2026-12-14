import MomentSequence101
import MomentTensor101
import MomentKernel101

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
noncomputable section

namespace Mom101

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsFiniteMeasure m]

/-- A one-dimensional L¹ marginal limit agrees with the weak limit. -/
theorem same {F : ℕ → Z → ℝ} {f : Z → ℝ} {B : ℝ}
    (b : ∀ j, Bdd m B (F j)) (d : Bdd m B f) (c : ℝ)
    (weak : ∀ r : Z → ℝ, Integrable r m → Tendsto
      (fun j => ∫ z, r z * F j z ∂m) atTop (𝓝 (∫ z, r z * f z ∂m)))
    (marg : Tendsto (fun j => ∫ z, ‖F j z - c‖ ∂m) atTop (𝓝 0)) :
    ∀ᵐ z ∂m, f z = c := by
  let r (z) := f z - c
  have ir : Integrable r m := d.integrable.sub' (integrable_const _)
  have e : Bdd m (B+‖c‖) r := by
    refine ⟨ir.1,?_⟩
    filter_upwards [d.bd] with z hz
    exact (norm_sub_le (f z) c).trans (by linarith)
  have l := (weak r ir).sub_const (∫ z, r z * c ∂m)
  have r' : Tendsto (fun j => (∫ z, r z * F j z ∂m) - ∫ z, r z * c ∂m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (show Tendsto _ atTop (𝓝 0) from
      (by simpa only [zero_mul] using marg.mul_const (B+‖c‖) :
        Tendsto (fun j => (∫ z, ‖F j z - c‖ ∂m) * (B+‖c‖)) atTop (𝓝 0)))
    simpa only [Real.norm_eq_abs, mul_comm _ (r _)]
      using e.norm_err (b j).integrable (integrable_const c)
  have zl : (∫ z, r z * f z ∂m) - ∫ z, r z * c ∂m = 0 := tendsto_nhds_unique l r'
  rw [← integral_sub (d.pair ir) (ir.mul_const c)] at zl
  simp only [← mul_sub] at zl
  have z0 := (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg (r z))
      (e.pair ir)).mp zl
  filter_upwards [z0] with z hz
  change r z * r z = 0 at hz
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hz)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]

omit [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma frame_of_labels (p : C(X,Y)) (x : Test Y) (β : Measure Y)
    (h : ∀ t : ℝ, β {y | x y = t} = 0)
    {ν : Measure X} (q : ν.map p = β) :
    ∀ t : ℝ, ν {i | x (p i) = t} = 0 := by
  intro t
  have e := h t
  rw [← q,Measure.map_apply p.continuous.measurable
    (measurableSet_eq_fun x.continuous.measurable measurable_const)] at e
  exact e


open TopologicalSpace

omit [SecondCountableTopology Y] in
theorem cPick (ν : Measure Y) [IsFiniteMeasure ν] :
    Continuous (fun f : Test Y => ∫ a, f a ∂ν) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨ν.real univ,measureReal_nonneg⟩) ?_).continuous
  intro f g
  rw [Real.dist_eq,dist_eq_norm,← integral_sub (cint ν _) (cint ν _)]
  have e := (abs_integral_le_integral_abs (f := fun a => f a - g a) (μ := ν)).trans
    (integral_mono ((cint ν f).sub' (cint ν g)).abs (integrable_const ‖f-g‖)
      (show ∀ a, |f a - g a| ≤ ‖f-g‖ from fun a => by simpa using (f-g).norm_coe_le_norm a))
  rw [integral_const,smul_eq_mul] at e
  change _ ≤ ν.real univ * ‖f-g‖
  exact e

theorem test_eq (ν β : Measure Y) [IsFiniteMeasure ν] [IsFiniteMeasure β]
    (h : ∀ i : ℕ, (∫ a, denseSeq (Test Y) i a ∂ν) = ∫ a, denseSeq (Test Y) i a ∂β) :
    ν = β := by
  have q := (denseRange_denseSeq (Test Y)).equalizer (cPick ν) (cPick β) (funext h)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => congrFun q f.toContinuousMap)

omit [SecondCountableTopology X] [CompactSpace X] in
theorem Law.identify_label [TopologicalSpace Z] [NormalSpace Z] [BorelSpace Z] [m.WeaklyRegular]
    (p : C(X,Y)) (β : Measure Y) [IsFiniteMeasure β]
    {F : ℕ → Law m X} {L : Law m X}
    (bounds : ∀ f, ∃ B : ℝ, (∀ j, Bdd m B ((F j).pick f)) ∧ Bdd m B (L.pick f))
    (weak : ∀ f, ∀ r : Z →ᵇ ℝ, Tendsto (fun j => ∫ z, r z * (F j).pick f z ∂m)
      atTop (𝓝 (∫ z, r z * L.pick f z ∂m)))
    (marg : ∀ b : Test Y, Tendsto
      (fun j => ∫ z, ‖(F j).pick (b.comp p) z - ∫ y, b y ∂β‖ ∂m) atTop (𝓝 0)) :
    ∀ᵐ z ∂m, (L.atZ z).map p = β := by
  have h (i : ℕ) :
      ∀ᵐ z ∂m, (∫ y, denseSeq (Test Y) i y ∂((L.atZ z).map p)) =
        ∫ y, denseSeq (Test Y) i y ∂β := by
    let a := denseSeq (Test Y) i
    obtain ⟨_,b,d⟩ := bounds (a.comp p)
    have eq := same b d _ (fun _ ir => weak_l1 b d (weak _) ir) (marg a)
    filter_upwards [eq] with z hz
    rw [integral_map p.continuous.measurable.aemeasurable a.continuous.aestronglyMeasurable]
    exact hz
  exact (ae_all_iff.mpr h).mono fun z hz => test_eq _ _ hz

end Mom101
