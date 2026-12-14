import EscapeWalk101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape
open ProbabilityTheory TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology Y] 
  {Q : Set Pt} {B : ℝ} {T : Pt → Measure X} 
   {β : Measure Y} [IsFiniteMeasure β]

variable {D : Kernel (Pt × Y) X} [IsMarkovKernel D] {p : C(X,Y)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {F : C(Y,E →L[ℝ] ℝ)} {ν : Measure Pt} [IsFiniteMeasure ν]

/-- A sampled label sees each of its countable neighborhoods with positive mass
in its own section. No escape-direction selector has to be measurable. -/
theorem sections {M : Set (Pt × Y)} (m : MeasurableSet M) :
    ∀ᵐ a ∂β, ∀ᵐ z ∂ν, (z,a) ∈ M → ∀ U : Set Y, IsOpen U → a ∈ U →
      ∃ r : Set Y, r ⊆ U ∧ β (Prod.mk z ⁻¹' M ∩ r) ≠ 0 := by
  obtain ⟨b,cb,_,tb⟩ := exists_countable_basis Y
  let H (r : Set Y) (z : Pt) := β (Prod.mk z ⁻¹' M ∩ r)
  have h (r : Set Y) (hr : r ∈ b) :
      ∀ᵐ a ∂β, ∀ᵐ z ∂ν, (z,a) ∈ M ∧ a ∈ r → H r z ≠ 0 := by
    have mr : MeasurableSet r := (tb.isOpen hr).measurableSet
    have mh : Measurable (H r) := by
      exact measurable_measure_prodMk_left (ν := β) (m.inter (mr.preimage measurable_snd))
    have mm : MeasurableSet {x : Pt × Y | x ∈ M ∧ x.2 ∈ r → H r x.1 ≠ 0} :=
      (m.inter (mr.preimage measurable_snd)).imp
        (measurableSet_eq_fun (mh.comp measurable_fst) measurable_const).compl
    apply (Measure.ae_ae_comm (p := fun z a => (z,a) ∈ M ∧ a ∈ r → H r z ≠ 0) mm).mp
    refine Eventually.of_forall fun z => ?_
    by_cases e : H r z = 0
    · exact ae_iff.mpr (measure_mono_null (show {a | ¬((z,a) ∈ M ∧ a ∈ r → H r z ≠ 0)} ⊆
        Prod.mk z ⁻¹' M ∩ r from fun _ ha => Classical.not_imp.mp ha |>.1) e)
    exact Eventually.of_forall fun _ _ => e
  filter_upwards [(ae_ball_iff cb).mpr h] with a ha
  filter_upwards [(ae_ball_iff cb).mpr ha] with z hz t U hU au
  obtain ⟨r,hr,ar,ru⟩ := tb.exists_subset_of_mem_open au hU
  exact ⟨r,ru,hz r hr ⟨t,ar⟩⟩

omit [BorelSpace Y] [IsFiniteMeasure β] [SecondCountableTopology Y] in
theorem bracket {M : Set (Pt × Y)} {a : Y} {z : Pt}
    (localMass : ∀ U : Set Y, IsOpen U → a ∈ U →
      ∃ r : Set Y, r ⊆ U ∧ β (Prod.mk z ⁻¹' M ∩ r) ≠ 0)
    {e : E} (vanish : ∀ᵐ x ∂β, (z,x) ∈ M → F x e = 0) : F a e = 0 := by
  by_contra bad
  obtain ⟨r,hr,n⟩ := localMass {x | F x e ≠ 0}
    (isOpen_ne_fun (F.continuous.clm_apply continuous_const) continuous_const) bad
  apply n
  refine measure_mono_null ?_ (ae_iff.mp vanish)
  intro x hx ok
  exact hr hx.2 (ok hx.1)

omit [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure β] in
theorem finite_kit [ProperSpace E] (s : Spans β F)
    {P : Y → Prop} (p : ∀ᵐ a ∂β, P a) :
    ∃ t : Finset {a // P a}, ∀ e : E, ‖e‖ = 1 → ∃ i : ↥t, F i.val.val e ≠ 0 := by
  let U (a : {a // P a}) := {e | F a.val e ≠ 0}
  have op (a) : IsOpen (U a) := isOpen_ne_fun (F a.val).continuous continuous_const
  have cover : sphere (0 : E) 1 ⊆ ⋃ a, U a := by
    intro e he
    by_contra bad
    have ee : e = 0 := s e (p.mono fun a pa => by
      by_contra u
      exact bad (mem_iUnion.mpr ⟨⟨a,pa⟩,u⟩))
    rw [ee,mem_sphere_zero_iff_norm,norm_zero] at he
    exact zero_ne_one he
  obtain ⟨t,h⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover U op cover
  refine ⟨t,fun e he => ?_⟩
  obtain ⟨i,hi,hU⟩ := mem_iUnion₂.mp (h (mem_sphere_zero_iff_norm.mpr he))
  exact ⟨⟨i,hi⟩,hU⟩

end Mom101.Escape
