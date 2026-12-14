import RectRedraw101
import Mathlib.Probability.Kernel.Disintegration.Integral

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
theorem witnesses {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (m : Measurable f)
    {p : X → Prop} (h : ∀ᵐ i ∂μ, p i) :
    ∀ᵐ z ∂μ.map f, ∃i, p i ∧ f i = z := by
  cases isEmpty_or_nonempty X with
  | inl i =>
    have z : μ = 0 := by ext; simp [Set.eq_empty_of_isEmpty]
    simp [z]
  | inr i =>
    let ν : Measure (Y × X) := μ.map (fun i => (f i,i))
    have gj := m.prodMk measurable_id'
    have eq : ν.fst = μ.map f := by unfold ν; rw [Measure.fst,Measure.map_map measurable_fst gj];rfl
    have gr : ∀ᵐ z ∂ν, f z.2 = z.1 := by
      apply (ae_map_iff gj.aemeasurable (measurableSet_eq_fun (m.comp measurable_snd)
        measurable_fst)).mpr
      exact Eventually.of_forall fun _ => rfl
    have a : ∀ᵐ z ∂ν, p z.2 := by
      have u : ν.map Prod.snd = μ := by
        unfold ν
        rw [Measure.map_map measurable_snd gj]
        exact Measure.map_id
      exact ae_of_ae_map measurable_snd.aemeasurable (u.symm ▸ h)
    rw [←eq]
    have b := a.and gr
    rw [← ν.disintegrate ν.condKernel] at b
    exact (Measure.ae_ae_of_ae_compProd b).mono fun _ k => k.exists

namespace Sight
open Motion Graph
variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MetricSpace J] [MeasurableSpace J] [BorelSpace J] [CompactSpace J]
  {P : Fiber A J} {Φ : Pt → Pt} {z o : Pt} {r : ℕ → ℝ}

omit [CompactSpace J] in
theorem marks [SecondCountableTopology A] [SecondCountableTopology J] (P : Fiber A J)
    {p : A × ℝ → Prop} (h : ∀ᵐ i ∂law P.ν, P.θ i ≠ 0 → p i) :
    ∀ᵐ z ∂volume, ∀ᵐ j ∂P.β z, ∃ i, p i ∧ P.Γ i = z ∧ P.mark i = j := by
  let μ := (law P.ν).withDensity (fun i => ENNReal.ofReal (P.θ i))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal P.total.hasFiniteIntegral
  have u : ∀ᵐ i ∂μ,p i := by
    unfold μ
    rw [ae_withDensity_iff P.wt.ennreal_ofReal]
    exact h.mono fun i hi a => hi (by intro e; simp [e] at a)
  have g := witnesses μ (P.meas.prodMk P.tag) u
  unfold μ at g
  rw [P.push] at g
  filter_upwards [Measure.ae_ae_of_ae_compProd g] with w b
  filter_upwards [b] with j k
  obtain ⟨i,v,e⟩ := k
  exact ⟨i,v,congrArg Prod.fst e,congrArg Prod.snd e⟩

structure Physical (P : Fiber A J) (Φ : Pt → Pt) where
  label : C(J,A)
  x : C(A,ℝ)
  V : C(J,Pt)
  B : ℝ
  bd : ∀ j, ‖V j‖ ≤ B
  cap : P.K ≤ B
  leaf : ∀ᵐ a ∂P.ν, (∃ L, LipschitzOnWith L (fun t => P.Γ (a,t)) (Icc 0 1)) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),
      HasDerivAt (fun t => P.Γ (a,t)) (V (P.mark (a,t))) t
  marked : ∀ᵐ i ∂law P.ν, P.θ i ≠ 0 →
    label (P.mark i) = i.1 ∧ i.2 ∈ Ioo (0:ℝ) 1 ∧
    HasDerivAt (fun t => P.Γ (i.1,t)) (V (P.mark i)) i.2 ∧
    ∃ (y : ℝ) (s : ℝ → ℝ), MonotoneOn s (Ioo 0 1) ∧
      ∀ u ∈ Ioo (0:ℝ) 1, Φ (move (x i.1) y (s u)) = P.Γ (i.1,u)

namespace Physical
variable (E : Physical P Φ) {C : Chart Φ z}

def lift (R : Redraw A C r) (o : Pt) (n : ℕ) : Trace J (A × I) where
  angle p := R.actual o n (E.label p.2) p.1
  speed j := ‖E.V j‖
  ma := (R.ma o n).comp ((E.label.continuous.measurable.comp measurable_snd).prodMk measurable_fst)
  ms := E.V.continuous.norm.measurable
  nn _ := norm_nonneg _
  top := ⟨_,E.bd⟩

def kernel (R : Redraw A C r) (o : Pt) (hr : ∀ n,0 < r n) (n : ℕ) (x : Pt) :=
  (E.lift R o n).lawAt P (focus z o r hr n) x

instance (R : Redraw A C r) (o : Pt) (hr : ∀ n,0 < r n) (n : ℕ) (x : Pt) :
    IsFiniteMeasure (E.kernel R o hr n x) := by unfold kernel; infer_instance

def u (C : Chart Φ z) : C(A × I,ℝ) :=
  ⟨fun b => (ray C.M (E.x b.1)).1,((ray_cont C.M).comp (E.x.continuous.comp continuous_fst)).fst⟩
def v (C : Chart Φ z) : C(A × I,ℝ) :=
  ⟨fun b => (ray C.M (E.x b.1)).2,((ray_cont C.M).comp (E.x.continuous.comp continuous_fst)).snd⟩

def predictor (C : Chart Φ z) (j : J) := ‖E.V j‖ • ray C.M (E.x (E.label j))
omit [BorelSpace A] [CompactSpace A] [BorelSpace J] [CompactSpace J] in
theorem cpredict (C : Chart Φ z) : Continuous (E.predictor C) :=
  E.V.continuous.norm.smul ((ray_cont C.M).comp (E.x.continuous.comp E.label.continuous))
def flow (C : Chart Φ z) : Motion P E.B where
  D := E.predictor C
  V := E.V
  md := (E.cpredict C).measurable
  mv := E.V.continuous.measurable
  bd j := by
    rw [predictor,norm_smul,Real.norm_of_nonneg (norm_nonneg _),ray_norm,mul_one]
    exact E.bd _
  bv := E.bd
  cap := E.cap
  leaf := E.leaf

variable [SecondCountableTopology A] [SecondCountableTopology J]
theorem present :
    ∀ᵐ z ∂volume, ∀ C : Chart Φ z, ∀ {o : Pt} {Ω : Set Pt},
      MeasurableSet Ω → Ω ⊆ Metric.closedBall o 1 →
      ∀ {r : ℕ → ℝ} (hr : ∀ n, 0 < r n), Tendsto r atTop (𝓝 0) →
      ∀ R : Redraw A C r,
        (∀ n, ∀ᵐ i ∂law P.ν, P.θ i ≠ 0 → R.valid P n i) →
      ∀ (L : ℝ), E.B ≤ L → ∀ f : C(A × I,ℝ), ‖f‖ ≤ L →
      ∃ D : ℕ → Leaf Ω (L*L*P.K),
        Tendsto (fun n => (D n).loss) atTop (𝓝 0) ∧
        Tendsto (fun n => (D n).tips) atTop (𝓝 0) ∧
        (∀ n x, (D n).X x = ∫ j, E.u C j * f j ∂E.kernel R o hr n x) ∧
        (∀ n x, (D n).Y x = ∫ j, E.v C j * f j ∂E.kernel R o hr n x) := by
  filter_upwards [marks P E.marked,leaf_graph (X := A × I) P] with w hm hg
  intro C o Ω op sub r hr sr R val
  obtain ⟨b,hb,p⟩ := R.tolerance (o := o) P hr sr
  have ok : ∀ᵐ j ∂P.β w, E.predictor C j = E.V j := by
    filter_upwards [hm] with j m
    obtain ⟨i,⟨lab,t,d,y,s,v,f⟩,e,rfl⟩ := m
    rw [predictor,lab]
    subst w
    exact line (γ := fun a => P.Γ (i.1,a)) C t d y v f
  refine hg (E.flow C) (E.cpredict C) E.V.continuous ok op sub hr sr hb
    (E.lift R o) R.predicted (E.u C) (E.v C) R.mp (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro n
  filter_upwards [E.marked,val n] with i f t d l
  change Dist.dist (R.actual o n (E.label (P.mark i)) _) _ ≤ _
  rw [(f l).1]
  exact p _ _ (t l) d
end Physical
end Sight
end
end Rect101.Shift.Cut
