import EscapeSlab101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {κ : Kernel Pt Y} [IsFiniteKernel κ] {l : C(Y,D →L[ℝ] ℝ)}
open TopologicalSpace

omit [MeasurableSpace D] [BorelSpace D] in
lemma trap_ms (l : C(Y,D →L[ℝ] ℝ)) (κ : Kernel Pt Y) [IsFiniteKernel κ]
    (q : ENNReal) {B : Set D} (hB : IsCompact B) :
    MeasurableSet {z | ∃ d ∈ B, q ≤ κ z {y | l y d = 0}} := by
  classical
  rcases B.eq_empty_or_nonempty with e|e
  · simp [e]
  have : Nonempty B := e.to_subtype
  let c := denseSeq B
  let r (n : ℕ) := (1/2 : ℝ)^n
  have eq : {z | ∃ d ∈ B, q ≤ κ z {y | l y d = 0}} =
      ⋂ n, ⋃ j, {z | q ≤ κ z (slab l (c j).val (r n))} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · rintro ⟨d,hd,hm⟩ n
      obtain ⟨j,hj⟩ := (denseRange_denseSeq B).exists_dist_lt ⟨d,hd⟩
        (show 0 < r n by unfold r; positivity)
      refine ⟨j,hm.trans (measure_mono ?_)⟩
      rw [←slab_zero]
      exact slab_sub (by rw [zero_add,dist_comm];exact hj.le)
    · intro h
      choose f hf using h
      obtain ⟨d,hd,φ,mφ,hφ⟩ := hB.tendsto_subseq (x := fun n => (c (f n)).val)
        fun n => (c (f n)).property
      have t : Tendsto r atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact ⟨d,hd,slab_lim hφ (t.comp mφ.tendsto_atTop) (fun n => hf (φ n))⟩
  rw [eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (κ.measurable_coe (slab_ms _ _))

theorem trap_pick (l : C(Y,D →L[ℝ] ℝ)) (κ : Kernel Pt Y) [IsFiniteKernel κ]
    (q : ENNReal) (B : Set D) (hB : IsCompact B) :
    ∃ f : Pt → D, Measurable f ∧ ∀ z,
      (∃ d ∈ B, q ≤ κ z {y | l y d = 0}) → f z ∈ B ∧ q ≤ κ z {y | l y (f z) = 0} := by
  let S := {z | ∃ d ∈ B, q ≤ κ z {y | l y d = 0}}
  have ms : MeasurableSet S := trap_ms l κ q hB
  let H (z : S) := B ∩ {d | q ≤ κ z.val {y | l y d = 0}}
  have hit (A : Set D) (ha : IsCompact A) : MeasurableSet {z | ∃ d ∈ A, d ∈ H z} := by
    have m := (trap_ms l κ q (ha.inter hB)).preimage
      (measurable_subtype_coe (p := fun z => z ∈ S))
    simpa [H,Set.preimage,and_assoc] using m
  obtain ⟨u,mu,hu⟩ := compact_pick H (fun _ => hB.isClosed.inter trap_closed)
    (fun z => by obtain ⟨d,hd,he⟩ := z.property; exact ⟨d,hd,he⟩) hit
  have e := MeasurableEmbedding.subtype_coe ms
  refine ⟨Function.extend Subtype.val u 0, e.measurable_extend mu measurable_const,
    fun z hz => ?_⟩
  have k := e.injective.extend_apply u (0 : Pt → D) ⟨z,hz⟩
  change Function.extend Subtype.val u 0 z = u ⟨z,hz⟩ at k
  rw [k]
  exact hu ⟨z,hz⟩

end Mom101.Escape.Jet
