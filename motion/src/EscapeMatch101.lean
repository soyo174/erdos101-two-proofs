import EscapeRecover101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  {Φ : Pt → Pt} {L : Pool Y Φ} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} {F : C(Y,E →L[ℝ] ℝ)} {A : D →L[ℝ] Pt →L[ℝ] E}


open Pack

variable {T : (Fin 4 → Y) → Fin 4 → ℝ}
    {γ : Measure (Fin 4 → Y)} [IsFiniteMeasure γ] {a : ENNReal}
    {ρ : Kernel Pt (Fin 4 → Y)} [IsFiniteKernel ρ]


open TopologicalSpace

omit [MeasurableSpace D] [BorelSpace D] [Nonempty Y] [SecondCountableTopology Y] in
lemma fits_ms (l : C(Y,D →L[ℝ] ℝ)) (mt : ∀ i, Measurable fun w => T w i)
    (ρ : Kernel Pt (Fin 4 → Y)) [IsFiniteKernel ρ] (a : ENNReal) {B : Set D}
    (hB : IsCompact B) :
    MeasurableSet {z | ∃ d ∈ B, a ≤ ρ z (exacts l T d)} := by
  classical
  rcases B.eq_empty_or_nonempty with e|e
  · simp [e]
  have : Nonempty B := e.to_subtype
  let c := denseSeq B
  let r (n : ℕ) := (1/2 : ℝ)^n
  have eq : {z | ∃ d ∈ B, a ≤ ρ z (exacts l T d)} =
      ⋂ n, ⋃ j, {z | a ≤ ρ z (score l T (c j).val (‖l‖*r n))} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · rintro ⟨d,hd,hm⟩ n
      obtain ⟨j,hj⟩ := (denseRange_denseSeq B).exists_dist_lt ⟨d,hd⟩
        (show 0 < r n by unfold r; positivity)
      refine ⟨j,hm.trans (measure_mono fun w hw i => ?_)⟩
      have k : ‖(c j).val - d‖ ≤ r n := by
        rw [←dist_eq_norm,dist_comm]
        exact hj.le
      rw [←hw i,←map_sub,←Real.norm_eq_abs]
      exact ((l (w i)).le_opNorm _).trans
        (mul_le_mul (l.norm_coe_le_norm _) k (norm_nonneg _) ((norm_nonneg (l (w i))).trans (l.norm_coe_le_norm (w i))))
    · intro h
      choose f hf using h
      obtain ⟨d,hd,φ,mφ,hφ⟩ := hB.tendsto_subseq (x := fun n => (c (f n)).val)
        fun n => (c (f n)).property
      have t : Tendsto r atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have ht : Tendsto (fun n => ‖l‖*r (φ n)) atTop (𝓝 0) := by
        simpa using (t.comp mφ.tendsto_atTop).const_mul ‖l‖
      refine ⟨d,hd,recover (u := fun n => (c (f (φ n))).val) mt (fun n => hf (φ n)) ht ?_⟩
      intro ψ m g y hg
      exact tendsto_nhds_unique (g.continuous.continuousAt.tendsto.comp
        (hφ.comp m.tendsto_atTop)) hg
  rw [eq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (ρ.measurable_coe (score_ms _ mt _ _))

omit [SecondCountableTopology Y] [Nonempty Y] in
theorem fit_pick (l : C(Y,D →L[ℝ] ℝ)) (mt : ∀ i, Measurable fun w => T w i)
    (κ : Kernel Pt (Fin 4 → Y)) [IsFiniteKernel κ]
    (q : ENNReal) (B : Set D) (hB : IsCompact B) :
    ∃ f : Pt → D, Measurable f ∧ ∀ z,
      (∃ d ∈ B, q ≤ κ z (exacts l T d)) → f z ∈ B ∧ q ≤ κ z (exacts l T (f z)) := by
  let S := {z | ∃ d ∈ B, q ≤ κ z (exacts l T d)}
  have ms : MeasurableSet S := fits_ms l mt κ q hB
  let H (z : S) := B ∩ {d | q ≤ κ z.val (exacts l T d)}
  have hit (A : Set D) (ha : IsCompact A) : MeasurableSet {z | ∃ d ∈ A, d ∈ H z} := by
    have m := (fits_ms l mt κ q (ha.inter hB)).preimage
      (measurable_subtype_coe (p := fun z => z ∈ S))
    simpa [H,Set.preimage,and_assoc] using m
  obtain ⟨u,mu,hu⟩ := compact_pick H (fun _ => hB.isClosed.inter (closed_recovery l mt))
    (fun z => by obtain ⟨d,hd,he⟩ := z.property; exact ⟨d,hd,he⟩) hit
  have e := MeasurableEmbedding.subtype_coe ms
  refine ⟨Function.extend Subtype.val u 0, e.measurable_extend mu measurable_const,
    fun z hz => ?_⟩
  have k := e.injective.extend_apply u (0 : Pt → D) ⟨z,hz⟩
  change Function.extend Subtype.val u 0 z = u ⟨z,hz⟩ at k
  rw [k]
  exact hu ⟨z,hz⟩

end Mom101.Escape.Jet
