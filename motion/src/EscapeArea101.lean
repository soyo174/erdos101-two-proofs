import EscapeDichotomy101

/-! Measurable graph region, with a direct lower bound from the unscaled
quantile. The countably many finite-index laws are only needed a.e. -/

open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Mom101.Escape

variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E]

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsFiniteMeasure m]
    {T : Z → Measure X} {u : Test X} {F : C(Y,E →L[ℝ] ℝ)} {p : C(X,Y)}
    {β : Measure Y} {b : Z → Test X} {c : ℕ → ℝ} {d : ℝ} {G : ℕ → Z → E}

def region (T : Z → Measure X) (u : Test X) := {z | T z {x | |u x| = 1} = 0}

omit [CompactSpace X] in
theorem region_measurable (ht : Measurable T) (u : Test X) :
    MeasurableSet (region T u) :=
  measurableSet_eq_fun
    ((Measure.measurable_coe (measurableSet_eq_fun u.continuous.abs.measurable
      measurable_const)).comp ht) measurable_const

omit [NormedSpace ℝ E] in
theorem barrier {A : Set Z} {l : ℝ≥0∞} {R : ℝ}
    (mg : ∀ j, Measurable (G j)) (h : ∀ j, l ≤ m {z | ‖G j z‖ ≤ R})
    (ha : ∀ᵐ z ∂m, z ∉ A → Tendsto (fun j => ‖G j z‖) atTop atTop) :
    l ≤ m A := by
  let U (i : ℕ) := ⋃ j ≥ i, {z | ‖G j z‖ ≤ R}
  have meas (i) : MeasurableSet (U i) := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => measurableSet_le (mg j).norm measurable_const
  have down : Antitone U := fun _ _ hij => iUnion₂_mono' fun j h => ⟨j,hij.trans h,le_rfl⟩
  have q := tendsto_measure_iInter_atTop (μ := m) (fun i => (meas i).nullMeasurableSet)
    down ⟨0,measure_ne_top _ _⟩
  have big : l ≤ m (⋂ i, U i) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds q (Eventually.of_forall fun i => ?_)
    exact (h i).trans (measure_mono (subset_iUnion₂_of_subset i le_rfl (Subset.rfl)))
  refine big.trans (measure_mono_ae ?_)
  filter_upwards [ha] with z hz
  intro hz'
  by_contra hc'
  obtain ⟨i,hi⟩ := eventually_atTop.1 ((hz hc').eventually (eventually_gt_atTop R))
  obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.1 (mem_iInter.1 hz' i)
  exact (hi j hj).not_ge hzj

/-- Exactly the two conclusions needed by the angle/strip argument. -/
def Split (m : Measure Z) (T : Z → Measure X) (p : C(X,Y)) (u : Test X)
    (F : C(Y,E →L[ℝ] ℝ)) (b : Z → Test X) (G : ℕ → Z → E) (d : ℝ) :=
  ∀ᵐ z ∂m,
    (z ∈ region T u → ∃ g, Tendsto (fun j => G j z) atTop (𝓝 g) ∧
      On (T z) u (F.comp p) (b z) d g) ∧
    (z ∉ region T u → Tendsto (fun j => ‖G j z‖) atTop atTop ∧ Ends (T z) u (F.comp p))

theorem divide [ProperSpace E]
    {K : ℕ → Z → Measure X} [∀ j z, IsFiniteMeasure (K j z)] [∀ z, IsFiniteMeasure (T z)]
    (ht : Measurable T) (labels : ∀ᵐ z ∂m, (T z).map p = β)
    (weak : ∀ᵐ z ∂m, ∀ f : Test X, Tendsto (fun j => ∫ x, f x ∂K j z) atTop (𝓝 (∫ x, f x ∂T z)))
    (sp : Spans β F) (onGraph : ∀ j, ∀ᵐ z ∂m, On (K j z) u (F.comp p) (b z) (c j) (G j z))
    (hc : Tendsto c atTop (𝓝 d)) {l : ℝ≥0∞} {R : ℝ}
    (mg : ∀ j, Measurable (G j)) (h : ∀ j, l ≤ m {z | ‖G j z‖ ≤ R}) :
    MeasurableSet (region T u) ∧ l ≤ m (region T u) ∧ Split m T p u F b G d := by
  have v : Split m T p u F b G d := by
    filter_upwards [weak,labels,ae_all_iff.mpr onGraph] with z hz hl hg
    rcases dichotomy (K := fun j => K j z) (T := T z)
        hz hg hc (Spans.pull p hl sp) with ⟨h0,res⟩|⟨h0,res⟩
    · exact ⟨fun _ => res,fun h' => False.elim (h' h0)⟩
    · exact ⟨fun h' => False.elim (h0 h'),fun _ => res⟩
  exact ⟨region_measurable ht u,barrier mg h (v.mono fun _ hz e => (hz.2 e).1),v⟩

end Mom101.Escape
