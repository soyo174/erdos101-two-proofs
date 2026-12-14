import EscapeSieve101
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

variable {u : Test X} {G : ℕ → Pt → E} {b : Pt → Test X} {d : ℝ} {v : Y → Pt}
  [IsFiniteMeasure (area Q)]

def regular (D : Kernel (Pt × Y) X) (u : Test X) :=
  {l | D l {x | |u x| = 1} = 0}

omit [IsMarkovKernel D] [SecondCountableTopology Y] [MetricSpace Y] [BorelSpace Y] in
theorem regular_meas (u : Test X) (D : Kernel (Pt × Y) X) : MeasurableSet (regular D u) :=
  measurableSet_eq_fun (D.measurable_coe
    (measurableSet_eq_fun u.continuous.abs.measurable measurable_const)) measurable_const

def Solid (Q : Set Pt) (A : Set Pt) (M : Set (Pt × Y)) (v : Y → Pt)
    (F : C(Y,E →L[ℝ] ℝ)) (β : Measure Y) (a : Y) : Prop :=
  (∀ᵐ z ∂area Q, z ∈ A → (z,a) ∈ M) ∧
  (∀ᵐ z ∂area Q, (z,a) ∈ M → ∀ e : E,
    (∀ᵐ x ∂β, (z,x) ∈ M → F x e = 0) → F a e = 0) ∧
  ∃ S : Set Pt, (∀ᵐ z ∂area Q, z ∈ S) ∧
    ∀ s ∈ S, ∀ t ∈ S, ∀ k : ℝ, t = s + k • v a → (s,a) ∉ M → (t,a) ∉ M

omit [SecondCountableTopology Y] [BorelSpace Y] [BorelSpace X] [IsFiniteMeasure β]
   [IsFiniteMeasure (area Q)] in
theorem FiberSplit.bad (sf : FiberSplit Q T p u F b G d β D) :
    ∀ᵐ z ∂area Q, z ∉ region T u →
      ∃ e : E, ‖e‖ = 1 ∧ ∀ᵐ a ∂β, (z,a) ∈ regular D u → F a e = 0 := by
  filter_upwards [sf] with z hz h
  obtain ⟨e,he,ae⟩ := hz.2.2 h
  refine ⟨e,he,?_⟩
  filter_upwards [ae] with a ha ma
  by_contra ne
  have q : ∀ᵐ x ∂D (z,a), |u x| ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using (show D (z,a) {x | |u x| = 1} = 0 from ma)
  obtain ⟨x,hx,hy⟩ := ((ha ne).and q).exists
  exact hy hx

omit [IsMarkovKernel D] in
theorem FiberSplit.solid (sf : FiberSplit Q T p u F b G d β D)
    (mt : Measurable T) (st : Strips Q v β D) :
    ∀ᵐ a ∂β, Solid Q (region T u) (regular D u) v F β a := by
  have p0 : ∀ᵐ a ∂β, ∀ᵐ z ∂area Q, z ∈ region T u → (z,a) ∈ regular D u := by
    apply (Measure.ae_ae_comm (p := fun z a => z ∈ region T u → (z,a) ∈ regular D u)
      (((region_measurable mt u).preimage measurable_fst).imp (regular_meas u D))).mp
    filter_upwards [sf] with z hz
    by_cases h : z ∈ region T u
    · obtain ⟨g,_,cg⟩ := hz.2.1 h
      filter_upwards [cg] with a ha _
      have r : ∀ᵐ x ∂D (z,a), |u x| ≠ 1 := ha.mono fun x hx => by
        rw [hx]
        exact (crush_lt _).ne
      simpa only [regular,mem_ofPred_eq,not_not] using ae_iff.mp r
    exact Eventually.of_forall fun _ hy => False.elim (h hy)
  filter_upwards [p0,sections (β := β) (ν := area Q) (regular_meas u D),st] with a ha sa va
  refine ⟨ha,sa.mono fun _ h h₀ _ het => bracket (h h₀) het,?_⟩
  obtain ⟨S,hS,eq⟩ := va
  refine ⟨S,hS,?_⟩
  intro s hs t ht k rel
  simp only [regular,mem_ofPred_eq,eq s hs t ht k rel,imp_self]


variable {I : Type*} [Fintype I]
omit [BorelSpace Y] [BorelSpace X] [SecondCountableTopology Y]
    [IsFiniteMeasure β] [IsFiniteMeasure (area Q)] in
theorem FiberSplit.fire (sf : FiberSplit Q T p u F b G d β D)
    (l : I → Y) (solid : ∀ i, Solid Q (region T u) (regular D u) v F β (l i))
    (span : ∀ e, ‖e‖ = 1 → ∃ i, F (l i) e ≠ 0) :
    Flow Q (region T u)ᶜ (v ∘ l) := by
  choose S hs eq using fun i => (solid i).2.2
  let P (i : I) (z : Pt) :=
    z ∈ S i ∧ (z ∈ region T u → (z,l i) ∈ regular D u) ∧
    ((z,l i) ∈ regular D u → ∀ e : E, (∀ᵐ x ∂β, (z,x) ∈ regular D u → F x e = 0) →
      F (l i) e = 0)
  have hp (i) : ∀ᵐ z ∂area Q, P i z :=
    (hs i).and ((solid i).1.and (solid i).2.1)
  refine ⟨{z | (z ∉ region T u → ∃ e : E, ‖e‖ = 1 ∧
    ∀ᵐ a ∂β, (z,a) ∈ regular D u → F a e = 0) ∧ ∀ i, P i z},
    sf.bad.and (ae_all_iff.mpr hp),?_⟩
  intro z hz bad
  obtain ⟨e,he,q⟩ := hz.1 bad
  obtain ⟨i,dead⟩ := span e he
  have out : (z,l i) ∉ regular D u := fun mem => dead ((hz.2 i).2.2 mem e q)
  exact ⟨i,fun t ht yes =>
    eq i _ (hz.2 i).1 _ (ht.2 i).1 t rfl out ((ht.2 i).2.1 yes)⟩

end Mom101.Escape
