import MomentLabel101
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Sequential extraction for uniformly bounded measures on a fixed compact set.
A countable family of continuous tests embeds each compact mass interval. -/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal BoundedContinuousFunction
noncomputable section
namespace Mom101

variable {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D]

theorem compact_pick [CompactSpace D] (μ : ℕ → FiniteMeasure D) (B : ℝ≥0)
    (h : ∀ j, (μ j).mass ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ ρ : FiniteMeasure D,
      Tendsto (μ ∘ s) atTop (𝓝 ρ) := by
  let M := {ν : FiniteMeasure D | ν.mass ≤ B}
  let : CompactSpace M := isCompact_iff_compactSpace.mp
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace D B)
  let f : M → ℕ → ℝ := fun ν i => ∫ x, denseSeq (Test D) i x ∂(ν.val : Measure D)
  have hc : Continuous f := continuous_pi fun i =>
    (FiniteMeasure.continuous_integral_continuousMap (denseSeq (Test D) i)).comp
      continuous_subtype_val
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    exact test_eq (a.val : Measure D) (b.val : Measure D) fun i => congrFun he i
  let : FirstCountableTopology M :=
    (hc.isClosedEmbedding hi).isEmbedding.firstCountableTopology
  let t (j) : M := ⟨μ j,h j⟩
  obtain ⟨a,s,hs,lim⟩ := CompactSpace.tendsto_subseq t
  exact ⟨s,hs,a.val,(continuous_subtype_val.tendsto a).comp lim⟩

theorem supported_pick (μ : ℕ → FiniteMeasure D) (B : ℝ≥0)
    (h : ∀ j, (μ j).mass ≤ B) {Q : Set D} (cq : IsCompact Q)
    (hq : ∀ j, ∀ᵐ z ∂(μ j : Measure D), z ∈ Q) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ ρ : FiniteMeasure D,
      Tendsto (μ ∘ s) atTop (𝓝 ρ) := by
  let : CompactSpace Q := isCompact_iff_compactSpace.mp cq
  let ν j := (μ j).comap ((↑) : Q → D)
  obtain ⟨s,hs,a,lim⟩ := compact_pick ν B fun j =>
    ((μ j).mass_comap_le _).trans (h j)
  refine ⟨s,hs,a.map ((↑) : Q → D),?_⟩
  refine ((FiniteMeasure.continuous_map continuous_subtype_val).tendsto a |>.comp lim).congr ?_
  intro i
  apply Subtype.ext
  show ((μ (s i) : Measure D).comap ((↑) : Q → D)).map ((↑) : Q → D) = (μ (s i) : Measure D)
  rw [map_comap_subtype_coe cq.measurableSet, Measure.restrict_eq_self_of_ae_mem (hq _)]

end Mom101
