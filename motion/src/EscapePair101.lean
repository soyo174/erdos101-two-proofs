import EscapeFiber101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape
open ProbabilityTheory TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y] 
  {Q : Set Pt} {B : ℝ} {T : Pt → Measure X} 
   {β : Measure Y} [IsFiniteMeasure β]

variable {D : Kernel (Pt × Y) X} [IsMarkovKernel D] {p : C(X,Y)}

def read (D : Kernel (Pt × Y) X) (f : Test X) (a : Y) (z : Pt) :=
  ∫ x, f x ∂D (z,a)

omit [BorelSpace Y] [CompactSpace Y] [MetricSpace Y] [BorelSpace X] in
theorem read_bd (D : Kernel (Pt × Y) X) [IsMarkovKernel D] (f : Test X) (a : Y) (z : Pt) :
    ‖read D f a z‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := D (z,a))
    (Eventually.of_forall (f.norm_coe_le_norm))
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one,read] using h

theorem grad_bd (σ : Bump) (v z : Pt) :
    Measurable (grad σ v z) ∧ ∃ C, ∀ t, ‖grad σ v z t‖ ≤ C := by
  have cp : Continuous (Cargo.partialD (kernel σ) v) :=
    ((kreg σ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C,h⟩ := Cargo.partial_bound (kreg σ) (kcp σ) v
  exact ⟨(cp.comp (continuous_const.sub continuous_id)).measurable, C, fun t => h (z-t)⟩

variable {ν : Measure Pt} [IsFiniteMeasure ν]

def fluxQ (ν : Measure Pt) (D : Kernel (Pt × Y) X) (f : Test X) (σ : Bump)
    (v z : Pt) (a : Y) := ∫ t, grad σ v z t * read D f a t ∂ν

omit [BorelSpace Y] [CompactSpace Y] [MetricSpace Y] in
theorem asPair (D : Kernel (Pt × Y) X) [IsMarkovKernel D] (f : Test X)
    (σ : Bump) (v z : Pt) (ν : Measure Pt) [IsFiniteMeasure ν] (a : Y) :
    Integrable (fun t => grad σ v z t * read D f a t) ν := by
  obtain ⟨c,C,h⟩ := grad_bd σ v z
  exact (integrable_const (C * ‖f‖)).mono'
    (c.mul ((pick_measurable D.measurable f).comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      change ‖grad σ v z t * read D f a t‖ ≤ C * ‖f‖
      rw [norm_mul]
      exact mul_le_mul (h _) (read_bd D f a t) (norm_nonneg _) ((norm_nonneg _).trans (h t)))

theorem swap_read (h : Fibered Q p β T D) [IsFiniteMeasure (area Q)] (f : Test X) (b : Test Y)
    (σ : Bump) (v z : Pt) :
    (∫ t in Q, grad σ v z t * obs T ((b.comp p)*f) t) =
    ∫ a, b a * fluxQ (area Q) D f σ v z a ∂β := by
  let g (t : Pt) (a : Y) := grad σ v z t * (b a * read D f a t)
  obtain ⟨c,C,r⟩ := grad_bd σ v z
  have ig : Integrable (Function.uncurry g) ((area Q).prod β) := by
    refine (integrable_const (C*(‖b‖*‖f‖))).mono' (((c.comp measurable_fst).mul
      ((b.continuous.measurable.comp measurable_snd).mul
        (pick_measurable D.measurable f))).aestronglyMeasurable) ?_
    refine Eventually.of_forall ?_
    rintro ⟨t,a⟩
    change ‖grad σ v z t * (b a * read D f a t)‖ ≤ _
    rw [norm_mul,norm_mul]
    exact mul_le_mul (r t) (mul_le_mul (b.norm_coe_le_norm a) (read_bd D f a t)
      (norm_nonneg _) (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans (r t))
  calc
    _ = ∫ t, ∫ a, g t a ∂β ∂area Q := by
       apply integral_congr_ae
       filter_upwards [h.law] with t ht
       rw [ht f b]
       exact (integral_const_mul _ _).symm
    _ = _ := by
       rw [integral_integral_swap ig]
       apply integral_congr_ae
       refine Eventually.of_forall fun a => ?_
       change (∫ t, g t a ∂area Q) = b a * fluxQ (area Q) D f σ v z a
       rw [fluxQ,← integral_const_mul]
       exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _)


omit [BorelSpace Y] [CompactSpace Y] [MetricSpace Y] in
theorem fluxQ_bd (D : Kernel (Pt × Y) X) [IsMarkovKernel D] (f : Test X)
    (σ : Bump) (v z : Pt) (ν : Measure Pt) [IsFiniteMeasure ν] (β : Measure Y)
    [IsFiniteMeasure β] : ∃ C, Bdd β C (fluxQ ν D f σ v z) := by
  let g (t : Pt) (a : Y) := grad σ v z t * read D f a t
  obtain ⟨c,C,r⟩ := grad_bd σ v z
  have bd (t a) : ‖g t a‖ ≤ C*‖f‖ := by
    unfold g
    rw [norm_mul]
    exact mul_le_mul (r t) (read_bd D f a t) (norm_nonneg _) ((norm_nonneg _).trans (r t))
  have ig : Integrable (Function.uncurry g) (ν.prod β) :=
    (integrable_const (C*‖f‖)).mono' (((c.comp measurable_fst).mul
      (pick_measurable D.measurable f)).aestronglyMeasurable)
      (Eventually.of_forall fun q => bd q.1 q.2)
  exact ⟨_,ig.integral_prod_right.aestronglyMeasurable,
    Eventually.of_forall fun a => norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun t => bd t a)⟩

omit [BorelSpace Y] [CompactSpace Y] [MetricSpace Y] in
theorem fluxQ_point (D : Kernel (Pt × Y) X) [IsMarkovKernel D] (f : Test X)
    (σ : Bump) (v z : Pt) (ν : Measure Pt) [IsFiniteMeasure ν] (a : Y) :
    fluxQ ν D f σ v z a =
      v.1 * fluxQ ν D f σ e₁ z a + v.2 * fluxQ ν D f σ e₂ z a := by
  unfold fluxQ
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((asPair D f σ e₁ z ν a).const_mul _) ((asPair D f σ e₂ z ν a).const_mul _)]
  have h : v.1 • e₁ + v.2 • e₂ = v := by ext <;> simp [e₁,e₂]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have r : grad σ v z t = v.1 * grad σ e₁ z t + v.2 * grad σ e₂ z t := by
    unfold grad Cargo.partialD
    simpa only [map_add,map_smul,smul_eq_mul] using
      (congrArg (fderiv ℝ (kernel σ) (z-t)) h).symm
  simp only [r]
  ring

end Mom101.Escape
