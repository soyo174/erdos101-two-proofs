import EscapeCluster101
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

def score (l : C(Y,D →L[ℝ] ℝ)) (T : (Fin 4 → Y) → Fin 4 → ℝ) (d : D) (r : ℝ) :=
  {w | ∀ i, |l (w i) d - T w i| ≤ r}

def exacts (l : C(Y,D →L[ℝ] ℝ)) (T : (Fin 4 → Y) → Fin 4 → ℝ) (d : D) :=
  {w | ∀ i, l (w i) d = T w i}

lemma often_mass {Z : Type} [MeasurableSpace Z] {m : Measure Z} [IsFiniteMeasure m]
    (S : ℕ → Set Z) (ms : ∀ i, MeasurableSet (S i))
    (high : ∀ i, a ≤ m (S i)) : a ≤ m {y | ∃ᶠ n in atTop, y ∈ S n} := by
  let Q (n : ℕ) := ⋃ j ≥ n, S j
  have anti : Antitone Q := fun i j hij => iUnion₂_subset fun b hb =>
    subset_iUnion₂_of_subset b (hij.trans hb) (Set.Subset.refl _)
  have mq (n : ℕ) : MeasurableSet (Q n) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => ms _
  have eq : {y | ∃ᶠ n in atTop, y ∈ S n} = ⋂ n, Q n := by
    ext; simp only [Q,mem_ofPred_eq,frequently_atTop,mem_iInter,mem_iUnion,exists_prop]
  rw [eq]
  refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun i => (mq i).nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩) (fun i => ?_)
  exact (high i).trans (measure_mono (subset_iUnion₂_of_subset i le_rfl (Set.Subset.refl _)))

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] in
lemma score_ms (l : C(Y,D →L[ℝ] ℝ)) (mt : ∀ i, Measurable fun w => T w i) (d : D) (r : ℝ) :
    MeasurableSet (score l T d r) := by
  unfold score
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (continuous_abs.measurable.comp (((l.continuous.clm_apply (continuous_const (y := d))).measurable.comp
      (measurable_pi_apply i)).sub (mt i))) measurable_const

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] in
theorem recover {u : ℕ → D} {r : ℕ → ℝ} {d : D}
    (mt : ∀ i, Measurable fun w => T w i)
    (mass : ∀ n, a ≤ γ (score l T (u n) (r n))) (hr : Tendsto r atTop (𝓝 0))
    (cluster : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (g : D →L[ℝ] ℝ) (y : ℝ),
      Tendsto (fun n => g (u (ψ n))) atTop (𝓝 y) → g d = y) :
    a ≤ γ (exacts l T d) := by
  refine (often_mass _ (fun _ => score_ms _ mt _ _) mass).trans
    (measure_mono fun w hw i => ?_)
  obtain ⟨φ,m,h⟩ := extraction_of_frequently_atTop hw
  apply cluster φ m
  apply tendsto_of_tendsto_of_dist tendsto_const_nhds
  apply squeeze_zero (fun _ => dist_nonneg) _ (hr.comp m.tendsto_atTop)
  intro j
  rw [dist_comm,Real.dist_eq]
  exact h j i

omit [MeasurableSpace D] [BorelSpace D] [CompactSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] in
theorem recover_unbounded (mt : ∀ i, Measurable fun w => T w i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b, a ≤ γ (score l T b ε)) :
    ∃ b, a ≤ γ (exacts l T b) := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  choose u hu using fun n => h (r n) (by unfold r; positivity)
  obtain ⟨φ,d,m,t⟩ := fixed_cluster u
  exact ⟨d,recover (u:=u ∘ φ) mt (fun n => hu (φ n)) (hr.comp m.tendsto_atTop) t⟩

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] in
lemma closed_recovery (l : C(Y,D →L[ℝ] ℝ)) (mt : ∀ i, Measurable fun w => T w i) :
    IsClosed {d | a ≤ γ (exacts l T d)} := by
  rw [isSeqClosed_iff_isClosed.symm]
  intro u d hu h
  apply recover (u := u) (r := fun _ => 0) mt _ tendsto_const_nhds
  · intro ψ m g y hg
    exact tendsto_nhds_unique (g.continuous.continuousAt.tendsto.comp
      (h.comp m.tendsto_atTop)) hg
  · intro n
    exact (show a ≤ γ (exacts l T (u n)) from hu n).trans (measure_mono fun w hw i =>
      by simp only [hw i,sub_self,abs_zero,le_refl])

end Mom101.Escape.Jet
