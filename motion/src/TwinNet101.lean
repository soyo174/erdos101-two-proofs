import ApertureNimbusDust101
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Regular
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
namespace Twins

variable {X : Type} [MetricSpace X] [SecondCountableTopology X] [CompactSpace X]

abbrev Ix (X : Type) [TopologicalSpace X] [SecondCountableTopology X] := Finset ↥(countableBasis X)

def tile (s : Ix X) : Set X := (⋃ u ∈ s, u.val)ᶜ

lemma tile_compact (s : Ix X) : IsCompact (tile s) :=
    (isOpen_biUnion fun u _ => (isBasis_countableBasis X).isOpen u.property).isClosed_compl.isCompact

open Classical in
def avoid (F : Set X) (s : Ix X) := s.filter (fun u => u.val ⊆ Fᶜ)

omit [CompactSpace X] in
lemma tiles (F : Set X) (cf : IsCompact F) :
    (∀ s, F ⊆ tile (avoid F s)) ∧ Antitone (fun s => tile (avoid F s)) ∧
      (⋂ s, tile (avoid F s)) = F := by
  classical
  have sub (s) : F ⊆ tile (avoid F s) := by
    intro x hx h
    obtain ⟨v,g,xv⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp g).2 xv hx
  refine ⟨sub,fun i j le => ?_,Subset.antisymm ?_ (subset_iInter sub)⟩
  · intro x hx no
    obtain ⟨v,g,xv⟩ := mem_iUnion₂.mp no
    exact hx (mem_iUnion₂.mpr ⟨v, Finset.mem_filter.mpr
      ⟨le (Finset.mem_filter.mp g).1,(Finset.mem_filter.mp g).2⟩,xv⟩)
  · intro x hx
    by_contra ne
    obtain ⟨v,hv,xv,inside⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ Fᶜ from ne) cf.isClosed.isOpen_compl
    let i : ↥(countableBasis X) := ⟨v,hv⟩
    exact (mem_iInter.mp hx ({i} : Ix X)) (mem_iUnion₂.mpr
      ⟨i, Finset.mem_filter.mpr ⟨by simp,inside⟩,xv⟩)

variable [MeasurableSpace X] [BorelSpace X] {Y : Type} [MeasurableSpace Y]
lemma limitsize (μ : Measure Y) [IsFiniteMeasure μ] {f g : Y → X}
    (mf : Measurable f) (mg : Measurable g) (F : Set X) (cf : IsCompact F) :
    ∃ s : ℕ → Ix X, (∀ n, F ⊆ tile (s n)) ∧
      Tendsto (fun n => μ {t | f t ∈ tile (s n) ∧ g t ∈ tile (s n)}) atTop
        (𝓝 (μ {t | f t ∈ F ∧ g t ∈ F})) := by
  classical
  have : Countable ↥(countableBasis X) := countable_coe_iff.mpr (countable_countableBasis X)
  obtain ⟨sub,mono,eq⟩ := tiles F cf
  let A (i : Ix X) := {t | f t ∈ tile (avoid F i) ∧ g t ∈ tile (avoid F i)}
  have meas (i : Ix X) : NullMeasurableSet (A i) μ := by
    have m := (tile_compact (avoid F i)).measurableSet
    exact ((m.preimage mf).inter (m.preimage mg)).nullMeasurableSet
  have anti : Antitone A := by
    intro i j le y hy
    exact ⟨mono le hy.1,mono le hy.2⟩
  have same : (⋂ i, A i) = {t | f t ∈ F ∧ g t ∈ F} := by
    ext y
    simp only [A,mem_iInter,mem_ofPred_eq,forall_and]
    constructor
    · intro a
      rw [← eq]
      exact ⟨mem_iInter.mpr a.1,mem_iInter.mpr a.2⟩
    · intro a
      exact ⟨fun i => sub i a.1,fun i => sub i a.2⟩
  have lim := tendsto_measure_iInter_atTop meas anti ⟨∅,measure_ne_top μ _⟩
  rw [same] at lim
  obtain ⟨d,hd⟩ := exists_seq_tendsto (atTop : Filter (Ix X))
  exact ⟨fun n => avoid F (d n),fun n => sub (d n),lim.comp hd⟩

end Twins
end
end Aperture101.Motion.Nimbus
