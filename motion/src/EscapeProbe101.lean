import EscapePair101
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

def Quiet (Q : Set Pt) (R : Frame X) (T : Pt → Measure X) : Prop :=
  ∀ n z, z ∈ Core Q (candle n) → ∀ f : Test X,
    (∫ t in Q, grad (candle n) e₁ z t * obs T (R.u * f) t) +
    (∫ t in Q, grad (candle n) e₂ z t * obs T (R.v * f) t) = 0

theorem probe {q : Y → ℝ} {C : ℝ} (bd : Bdd β C q)
    (h : ∀ b : Test Y, (∫ a, b a * q a ∂β) = 0) : ∀ᵐ a ∂β, q a = 0 := by
  let r (i : ℕ) (a : Y) := (0:ℝ)
  have hr (i : ℕ) : Bdd β |C| (r i) :=
    ⟨measurable_const.aestronglyMeasurable,Eventually.of_forall fun _ => by
      simpa only [r,norm_zero] using abs_nonneg C⟩
  have d : Bdd β |C| q := ⟨bd.meas,bd.bd.mono fun _ hx => hx.trans (le_abs_self C)⟩
  refine same hr d 0 (fun _ hi => weak_l1 hr d ?_ hi) (by simp [r])
  intro b
  have hb := h b.toContinuousMap
  change (∫ a, b a * q a ∂β) = 0 at hb
  rw [hb]
  simp [r]

variable {R : Frame X} [IsFiniteMeasure (area Q)]

theorem Quiet.fixed (qt : Quiet Q R T) (h : Fibered Q p β T D)
    {U V : Test Y} (r₁ : R.u = U.comp p) (r₂ : R.v = V.comp p)
    (f : Test X) (n : ℕ) (z : Pt) (hz : z ∈ Core Q (candle n)) :
    ∀ᵐ a ∂β, fluxQ (area Q) D f (candle n) (U a,V a) z a = 0 := by
  let x := fluxQ (area Q) D f (candle n) e₁ z
  let y := fluxQ (area Q) D f (candle n) e₂ z
  obtain ⟨C,hx⟩ := fluxQ_bd D f (candle n) e₁ z (area Q) β
  obtain ⟨L,hy⟩ := fluxQ_bd D f (candle n) e₂ z (area Q) β
  let w (a : Y) := U a * x a + V a * y a
  have bw : Bdd β (‖U‖*C+‖V‖*L) w := by
    refine ⟨(U.continuous.aestronglyMeasurable.mul hx.meas).add
      (V.continuous.aestronglyMeasurable.mul hy.meas),?_⟩
    filter_upwards [hx.bd,hy.bd] with a ha hb
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (U.norm_coe_le_norm _) ha (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (V.norm_coe_le_norm _) hb (norm_nonneg _) (norm_nonneg _))
  have test (b : Test Y) : (∫ a, b a * w a ∂β) = 0 := by
    have hu (A : Test Y) : A.comp p * (b.comp p * f) = ((b*A).comp p)*f :=
      by ext; simp only [ContinuousMap.comp_apply,ContinuousMap.mul_apply]; ring
    have hf := qt n z hz (b.comp p * f)
    rw [r₁,r₂,hu,hu,swap_read h f (b*U),swap_read h f (b*V),
      ← integral_add (hx.pair (cint β (b*U))) (hy.pair (cint β (b*V)))] at hf
    refine Eq.trans (integral_congr_ae ?_) hf
    exact Eventually.of_forall fun a => by
      simp only [w,x,y,mul_add,ContinuousMap.mul_apply,mul_assoc]
  filter_upwards [probe bw test] with a ha
  rw [fluxQ_point]
  exact ha


def field (Q : Set Pt) (D : Kernel (Pt × Y) X) (f : Test X) (a : Y) :=
  Q.indicator (read D f a)

omit [MetricSpace Y] [BorelSpace Y] [CompactSpace Y] in
theorem field_int (mq : MeasurableSet Q) (D : Kernel (Pt × Y) X) [IsMarkovKernel D]
    (f : Test X) (a : Y) : Integrable (field Q D f a) := by
  apply (integrable_indicator_iff mq).mpr
  change Integrable (read D f a) (area Q)
  exact (integrable_const ‖f‖).mono'
    ((pick_measurable D.measurable f).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable (Eventually.of_forall (read_bd D f a))

omit [MetricSpace Y] [BorelSpace Y] [BorelSpace X] [CompactSpace Y] [IsMarkovKernel D]
  [IsFiniteMeasure (area Q)] [CompactSpace X] in
theorem field_flux (mq : MeasurableSet Q) (f : Test X) (σ : Bump) (v z : Pt) (a : Y) :
    flux σ v z (field Q D f a) = fluxQ (area Q) D f σ v z a := by
  have h : (fun t => grad σ v z t * field Q D f a t) =
      Q.indicator (fun t => grad σ v z t * read D f a t) := by
    ext t
    by_cases ht : t ∈ Q <;> simp [field,ht]
  rw [flux,h,integral_indicator mq]
  rfl

def Strips (Q : Set Pt) (v : Y → Pt) (β : Measure Y) (D : Kernel (Pt × Y) X) :=
  ∀ᵐ a ∂β, ∃ S : Set Pt, (∀ᵐ z ∂area Q, z ∈ S) ∧
    ∀ s ∈ S, ∀ t ∈ S, ∀ k : ℝ, t = s + k • v a → D (t,a) = D (s,a)

theorem Quiet.strips [SecondCountableTopology X] (qt : Quiet Q R T)
    (h : Fibered Q p β T D) {U V : Test Y} (r₁ : R.u = U.comp p) (r₂ : R.v = V.comp p)
    (mq : MeasurableSet Q) (cv : Convex ℝ Q) (full : ∀ᵐ z ∂area Q, z ∈ interior Q) :
    Strips Q (fun a => (U a,V a)) β D := by
  let w := denseSeq (Test X)
  have hD (i : ℕ) : ∀ᵐ a ∂β, Silent Q (U a,V a) (field Q D (w i) a) := by
    apply simultaneously (field_int mq D (w i))
    intro n z hz
    filter_upwards [qt.fixed h r₁ r₂ (w i) n z hz] with a ha
    rwa [field_flux mq]
  filter_upwards [ae_all_iff.mpr hD] with a ha
  let S := {z | z ∈ interior Q ∧ ∀ i, Limit (field Q D (w i) a) z}
  refine ⟨S,full.and (ae_all_iff.mpr fun i =>
    ae_restrict_of_ae (candAe (field_int mq D (w i) a))),?_⟩
  intro s hs t ht k hk
  apply test_eq
  intro i
  have hh := (ha i).matches cv (field_int mq D (w i) a) hs.1 ht.1 hk (hs.2 i) (ht.2 i)
  rw [field,indicator_of_mem (interior_subset ht.1),indicator_of_mem (interior_subset hs.1)] at hh
  exact hh

end Mom101.Escape
