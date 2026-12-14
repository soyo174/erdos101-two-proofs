import EscapeMatch101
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

def recurrent (l : C(Y,D →L[ℝ] ℝ)) (T : (Fin 4 → Y) → Fin 4 → ℝ)
    (ρ : Kernel Pt (Fin 4 → Y)) : Prop :=
  0 < volume {z | ∃ a : ENNReal, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∃ b, a ≤ ρ z (score l T b ε)}

omit [IsFiniteMeasure γ] [Nonempty Y] [SecondCountableTopology Y] in
lemma recover_law (l : C(Y,D →L[ℝ] ℝ)) (mt : ∀ i, Measurable fun w => T w i)
    {p : (Fin 4 → Y) → Pt} (mp : Measurable p)
    (raw : volume ⊗ₘ ρ = γ.map (fun w => (p w,w))) (recurs : recurrent l T ρ) :
    ∃ G : Pt → D, Measurable G ∧ 0 < γ {w | ∀ i, l (w i) (G (p w)) = T w i} := by
  by_contra! bad
  have none (G : Pt → D) (m : Measurable G) : ∀ᵐ z ∂volume, ρ z (exacts l T (G z)) = 0 := by
    let A := {q : Pt × (Fin 4 → Y) | ∀ i, l (q.2 i) (G q.1) = T q.2 i}
    have ma : MeasurableSet A := by
      unfold A
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        (by fun_prop) ((mt i).comp measurable_snd)
    have q : (volume ⊗ₘ ρ) A = 0 := by
      rw [raw,Measure.map_apply (mp.prodMk measurable_id') ma]
      exact le_bot_iff.mp (bad G m)
    rw [Measure.compProd_apply ma] at q
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left ma)).mp q
  choose f mf hf using fun n k : ℕ => fit_pick l mt ρ (n : ENNReal)⁻¹ _
    (isCompact_closedBall 0 (k : ℝ))
  have all : ∀ᵐ z ∂volume, ∀ n k, ρ z (exacts l T (f n k z)) = 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => none _ (mf n k)
  apply (ne_of_gt recurs)
  refine measure_mono_null (t := {z | ¬ ∀ n k, ρ z (exacts l T (f n k z)) = 0}) ?_
    (ae_iff.mp all)
  rintro z ⟨a,hp,h⟩ zero
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hp.ne'
  obtain ⟨b,hb⟩ := recover_unbounded mt h
  obtain ⟨k,hk⟩ := exists_nat_ge ‖b‖
  have q := (hf n k z ⟨b,by simpa using hk,hn.le.trans hb⟩).2
  exact ((ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)).trans_le q).ne' (zero n k)

theorem chart_selection (R : Cloud Y) (l : C(Y,D →L[ℝ] ℝ))
    (U V : C(Y,ℝ)) {K : ℝ} (hk : R.K ≤ K)
    (h : (γ.map (fun w => (w 0,w 1))).map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (r : ∀ ρ : Kernel Pt (Fin 4 → Y), ∀ [IsFiniteKernel ρ],
      volume ⊗ₘ ρ = γ.map (fun w => (pos R w,w)) →
      recurrent l (fun w i => V (w i) - R.cross (w 0,w 1) * U (w i)) ρ) :
    ∃ G : Pt → D, Measurable G ∧ 0 < γ {w | ∀ i,
      l (w i) (G (pos R w)) = V (w i) - R.cross (w 0,w 1) * U (w i)} := by
  obtain ⟨ρ,f,q⟩ := construct (zero_lt_one.trans_le (R.big.trans hk)) h
  apply recover_law l _ (pos_ms R) q (r _ q)
  intro i
  exact (V.continuous.measurable.comp (measurable_pi_apply i)).sub
    ((R.mc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
      (U.continuous.measurable.comp (measurable_pi_apply _)))

end Mom101.Escape.Jet
