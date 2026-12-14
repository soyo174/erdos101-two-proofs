import EscapeGate101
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

variable [ProperSpace E]

theorem FiberSplit.propagate (sf : FiberSplit Q T p u F b G d β D)
    (mt : Measurable T) (st : Strips Q v β D) (sp : Spans β F)
    (x : Y → ℝ) (dif : ∀ t : ℝ, β {a | x a = t} = 0)
    (cr : ∀ a b, x a ≠ x b → Cross (v a) (v b))
    (cv : Convex ℝ Q) (cp : IsCompact Q) (full : ∀ᵐ z ∂area Q, z ∈ interior Q)
    (l : 0 < area Q (region T u)) : ∀ᵐ z ∂area Q, z ∈ region T u := by
  have so := sf.solid mt st
  obtain ⟨I,hI⟩ := finite_kit sp so
  let a (i : ↥I) : Y := i.val.val
  have avoid : ∀ᵐ y ∂β, ∀ i : ↥I, x (a i) ≠ x y := by
    refine ae_all_iff.mpr fun i => ?_
    exact (show ∀ᵐ y ∂β, x y ≠ x (a i) from
      ae_iff.mpr (by simpa only [not_not] using dif (x (a i)))).mono fun _ hy => hy.symm
  obtain ⟨J,hJ⟩ := finite_kit sp (so.and avoid)
  let b (j : ↥J) : Y := j.val.val
  have cross (i : ↥I) (j : ↥J) : Cross (v (a i)) (v (b j)) :=
    cr _ _ (j.val.property.2 i)
  have m := region_measurable mt u
  have e : area Q (Q \ (region T u)ᶜ) ≠ 0 := by
    rw [sdiff_eq,compl_compl,inter_comm]
    apply ne_of_gt
    unfold area at l ⊢
    rwa [Measure.restrict_apply' cp.measurableSet,inter_assoc,inter_self,
      ←Measure.restrict_apply' cp.measurableSet]
  have h := Flow.sweep cv cp full m.compl cross
    (sf.fire a (fun i => i.val.property) hI)
    (sf.fire b (fun j => j.val.property.1) hJ) e
  exact h.mono fun _ hy => Classical.byContradiction hy


def Affine (Q : Set Pt) (β : Measure Y) (v : Y → Pt)
    (F : C(Y,E →L[ℝ] ℝ)) (g : Pt → E) (R : Pt × Y → ℝ) (d : ℝ) :=
  ∀ᵐ a ∂β, ∃ S : Set Pt, (∀ᵐ z ∂area Q, z ∈ S) ∧
    ∀ s ∈ S, ∀ t ∈ S, ∀ k : ℝ, t = s + k • v a →
       F a (g t) + d * R (t,a) = F a (g s) + d * R (s,a)

variable [MeasurableSpace E] [BorelSpace E]

omit [ProperSpace E] [BorelSpace X] [BorelSpace Y] [SecondCountableTopology Y]
  [IsFiniteMeasure β] [IsFiniteMeasure (area Q)] [IsMarkovKernel D] in
theorem FiberSplit.converges (sf : FiberSplit Q T p u F b G d β D)
    (mark : ∀ᵐ z ∂area Q, z ∈ region T u) (mg : ∀ n, Measurable (G n)) :
    ∃ g : Pt → E, Measurable g ∧
      ∀ᵐ z ∂area Q, Tendsto (fun n => G n z) atTop (𝓝 (g z)) ∧
        ∀ᵐ a ∂β, ∀ᵐ x ∂D (z,a), u x = crush (F a (g z) + d * b z x) := by
  let r (z : Pt) := limUnder atTop (fun n => G n z)
  have conv : ∀ᵐ z ∂area Q, Tendsto (fun n => G n z) atTop (𝓝 (r z)) := by
    filter_upwards [sf,mark] with z hz mz
    obtain ⟨q,hq,_⟩ := hz.2.1 mz
    exact tendsto_nhds_limUnder ⟨q,hq⟩
  have mr := aemeasurable_of_tendsto_metrizable_ae' (fun n => (mg n).aemeasurable) conv
  refine ⟨mr.mk r,mr.measurable_mk,?_⟩
  filter_upwards [sf,mark,conv,mr.ae_eq_mk] with z hz mz cz ez
  obtain ⟨q,hq,a⟩ := hz.2.1 mz
  rw [← ez,← tendsto_nhds_unique hq cz]
  exact ⟨hq,a⟩

theorem FiberSplit.project [CompactSpace X] (sf : FiberSplit Q T p u F b G d β D)
    (mt : Measurable T) (st : Strips Q v β D) (sp : Spans β F)
    (x : Y → ℝ) (dif : ∀ t : ℝ, β {a | x a = t} = 0)
    (cr : ∀ a b, x a ≠ x b → Cross (v a) (v b))
    (cv : Convex ℝ Q) (cp : IsCompact Q) (full : ∀ᵐ z ∂area Q, z ∈ interior Q)
    (l : 0 < area Q (region T u)) (mg : ∀ n, Measurable (G n))
    {R : Pt × Y → ℝ} (mr : Measurable R) (shift : ∀ z a, b z a = R (z,p a)) :
    ∃ g : Pt → E, Measurable g ∧
      (∀ᵐ z ∂area Q, Tendsto (fun n => G n z) atTop (𝓝 (g z))) ∧
        Affine Q β v F g R d := by
  have mark := sf.propagate mt st sp x dif cr cv cp full l
  obtain ⟨g,gmeas,cg⟩ := sf.converges mark mg
  refine ⟨g,gmeas,cg.mono fun _ hh => hh.1,?_⟩
  have tests : ∀ᵐ a ∂β, ∀ᵐ z ∂area Q, (∫ y, u y ∂D (z,a)) =
      crush (F a (g z) + d * R (z,a)) := by
    have test : Measurable (fun q : Pt × Y => crush (F q.2 (g q.1) + d * R q)) :=
      crush_continuous.measurable.comp (((show Continuous (fun q : Y × E => F q.1 q.2) from
        (F.continuous.comp continuous_fst).clm_apply continuous_snd).measurable.comp
        (measurable_snd.prodMk (gmeas.comp measurable_fst))).add (measurable_const.mul mr))
    apply (Measure.ae_ae_comm (p := fun z a => (∫ y, u y ∂D (z,a)) =
        crush (F a (g z) + d * R (z,a)))
      (measurableSet_eq_fun (pick_measurable D.measurable u) test)).mp
    filter_upwards [sf,cg] with z hz h
    filter_upwards [hz.1,h.2] with a pa ha
    apply integral_eq_const
    filter_upwards [pa,ha] with y ey hy
    rw [hy,shift,ey]
  filter_upwards [st,tests] with a sa ta
  obtain ⟨S,hs,eq⟩ := sa
  refine ⟨{z | z ∈ S ∧ (∫ y, u y ∂D (z,a)) = crush (F a (g z) + d * R (z,a))},
    hs.and ta,?_⟩
  intro s ps t pt k rel
  apply crush_inj
  rw [← ps.2,← pt.2,eq s ps.1 t pt.1 k rel]

end Mom101.Escape
