import RectPhysical101

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section

namespace Sight.Physical
open Motion Graph
variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MetricSpace J] [MeasurableSpace J] [BorelSpace J] [CompactSpace J]
  {P : Fiber A J} {Φ : Pt → Pt} {z o : Pt} {r : ℕ → ℝ}
  (E : Physical P Φ)

def base (w : Pt) : Measure A :=
  ((P.β w).withDensity (fun j => ENNReal.ofReal ‖E.V j‖)).map E.label

instance (w : Pt) : IsFiniteMeasure (E.base w) := by
  have b : Integrable (fun j => ‖E.V j‖) (P.β w) :=
    Integrable.of_bound E.V.continuous.norm.measurable.aestronglyMeasurable E.B
      (Eventually.of_forall fun j => (Real.norm_of_nonneg (norm_nonneg _)).le.trans (E.bd j))
  have := isFiniteMeasure_withDensity_ofReal b.hasFiniteIntegral
  unfold base
  infer_instance

omit [CompactSpace A] [CompactSpace J] in
theorem read_base (w : Pt) (b : C(A,ℝ)) :
    (∫ a, b a ∂E.base w) = ∫ j, ‖E.V j‖ * b (E.label j) ∂P.β w := by
  rw [base,integral_map E.label.continuous.measurable.aemeasurable
    b.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ E.V.continuous.norm.measurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun j => by
    simp only [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul])

omit [CompactSpace A] [CompactSpace J] in
theorem bound_base :
    ∀ᵐ w ∂volume, (E.base w).real univ ≤ E.B * P.K := by
  filter_upwards [P.mass] with w h
  have e := E.read_base w 1
  simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] at e
  rw [e]
  exact (le_abs_self _).trans ((norm_integral_le_of_norm_le_const
    (μ := P.β w) (f := fun j => ‖E.V j‖) (C := E.B)
    (Eventually.of_forall fun j => (Real.norm_of_nonneg (norm_nonneg _)).le.trans
      (E.bd j))).trans (mul_le_mul_of_nonneg_left h (P.hk.trans E.cap)))

omit [CompactSpace A] [CompactSpace J] in
theorem read_label {C : Chart Φ z} (R : Redraw A C r)
    (hr : ∀ n, 0 < r n) (n : ℕ) (x : Pt) (b : C(A,ℝ)) :
    (∫ a, b a.1 ∂E.kernel R o hr n x) = ∫ a, b a ∂E.base ((focus z o r hr n).atW x) := by
  rw [E.read_base, kernel,(E.lift R o n).read P _ x (f := fun a => b a.1)
    (b.continuous.measurable.comp measurable_fst)]
  rfl

omit [CompactSpace J] in
theorem local_test (b : C(A,ℝ)) : Integrable (observe E.base b) := by
  let f : Pt × J → ℝ := fun p => ‖E.V p.2‖ * b (E.label p.2)
  have mf : Measurable f := ((E.V.continuous.norm.measurable.comp measurable_snd)).mul
    (b.continuous.measurable.comp (E.label.continuous.measurable.comp measurable_snd))
  have bf : ∀ p, ‖f p‖ ≤ E.B * ‖b‖ := by
    intro p
    simp only [f,norm_mul,norm_norm]
    exact mul_le_mul (E.bd _) (b.norm_coe_le_norm _) (norm_nonneg _) (P.hk.trans E.cap)
  unfold observe
  simp_rw [E.read_base]
  exact P.integrate mf bf

theorem scale_bound (Z : Zoom) {g : Fn} (ig : Integrable g)
    {Q : Set Pt} (mQ : MeasurableSet Q) (sub : Q ⊆ Metric.closedBall Z.o 1) :
    (∫ x in Q, ‖g (Z.atW x) - g Z.z‖) ≤ diskCost g Z.z Z.r := by
  let D := Metric.closedBall Z.z Z.r
  let e := fun w => |g w - g Z.z|
  let t := D.indicator e
  have h : Integrable t := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact (ig.integrableOn.sub (integrableOn_const (measure_closedBall_lt_top.ne))).abs
  have p : ∀ x ∈ Q, Z.atW x ∈ D := by
    intro x hx
    exact Z.preball (Subset.refl _) (show Z.atX (Z.atW x) ∈ Metric.closedBall Z.o 1 by
      rw [Z.xw]; exact sub hx)
  have it : Integrable (fun x => t (Z.atW x)) :=
    ((h.comp_add_left Z.z).comp_smul Z.pos.ne').comp_sub_right Z.o
  have nn : ∀ x, 0 ≤ t (Z.atW x) :=
    fun _ => indicator_nonneg (fun _ _ => abs_nonneg _) _
  have u := setIntegral_le_integral (s := Q) it (Eventually.of_forall nn)
  rw [Z.scaled, show t = _ from rfl,integral_indicator measurableSet_closedBall,
    inv_mul_eq_div] at u
  refine Eq.trans_le ?_ u
  apply setIntegral_congr_fun
  · exact mQ
  intro x hx
  change ‖g (Z.atW x) - g Z.z‖ = t (Z.atW x)
  rw [show t (Z.atW x) = e (Z.atW x) from indicator_of_mem (p x hx) _, Real.norm_eq_abs]

variable [SecondCountableTopology A]

omit [CompactSpace J] in
theorem marginal :
    ∀ᵐ z ∂volume, ∀ {C : Chart Φ z} {o : Pt} {Q : Set Pt}, MeasurableSet Q →
      Q ⊆ Metric.closedBall o 1 → ∀ {r : ℕ → ℝ} (hr : ∀ n, 0 < r n),
      Tendsto r atTop (𝓝 0) → ∀ (R : Redraw A C r) (b : C(A,ℝ)),
      Tendsto (fun n => ∫ x in Q, ‖(∫ a, b a.1 ∂E.kernel R o hr n x) -
        ∫ a, b a ∂E.base z‖) atTop (𝓝 0) := by
  have h := allTests (observe E.base) (fun b => (E.local_test b).locallyIntegrable)
    (mul_nonneg (P.hk.trans E.cap) P.hk) (E.bound_base.mono fun _ s => test_bound s)
  filter_upwards [h] with z hz
  intro C o Q mQ sub r hr sr R b
  have th : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sr,Eventually.of_forall hr⟩
  simp_rw [E.read_label]
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => scale_bound (focus z o r hr n) (E.local_test b) mQ sub) ((hz b).comp th)

end Sight.Physical
end
end Rect101.Shift.Cut
