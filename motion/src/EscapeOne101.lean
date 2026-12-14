import EscapeSelector101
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


def oneScore (l : C(Y,D →L[ℝ] ℝ)) (T : (Fin 4 → Y) → Fin 4 → ℝ)
    (i : Fin 4) (d : D) (r : ℝ) :=
  {w | |l (w i) d - T w i| ≤ r}

omit [MeasurableSpace D] [BorelSpace D] [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] in
lemma one_unbounded {i : Fin 4} (mt : Measurable fun w => T w i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b, a ≤ γ (oneScore l T i b ε)) :
    ∃ b, a ≤ γ {w | l (w i) b = T w i} := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  choose u hu using fun n => h (r n) (by unfold r; positivity)
  obtain ⟨φ,d,m,t⟩ := fixed_cluster u
  have ms (n : ℕ) : MeasurableSet (oneScore l T i (u (φ n)) (r (φ n))) :=
    measurableSet_le (continuous_abs.measurable.comp
      (((l.continuous.clm_apply (continuous_const (y := u (φ n)))).measurable.comp
        (measurable_pi_apply i)).sub mt)) measurable_const
  refine ⟨d,(often_mass _ ms (fun n => hu (φ n))).trans (measure_mono fun w hw => ?_)⟩
  obtain ⟨ψ,p,k⟩ := extraction_of_frequently_atTop hw
  apply t ψ p
  apply tendsto_of_tendsto_of_dist tendsto_const_nhds
  apply squeeze_zero (fun _ => dist_nonneg) _
    ((hr.comp m.tendsto_atTop).comp p.tendsto_atTop)
  intro j
  rw [dist_comm,Real.dist_eq]
  exact k j

omit [MeasurableSpace D] [BorelSpace D] [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] in
lemma one_recurrent {i : Fin 4} (mt : Measurable fun w => T w i)
    (sync : ∀ᵐ z ∂volume, ∀ (d : D) i j, ∀ᵐ w ∂ρ z, l (w i) d = T w i → l (w j) d = T w j)
    (hit : 0 < volume {z | ∃ a : ENNReal, 0 < a ∧ ∀ ε : ℝ, 0 < ε →
      ∃ b, a ≤ ρ z (oneScore l T i b ε)}) :
    recurrent l T ρ := by
  refine hit.trans_le (measure_mono_ae ?_)
  filter_upwards [sync] with z hz
  rintro ⟨a,ha,h⟩
  obtain ⟨d,hd⟩ := one_unbounded mt h
  refine ⟨a,ha,fun ε hp => ⟨d,hd.trans (measure_mono_ae ?_)⟩⟩
  filter_upwards [ae_all_iff.mpr (hz d i)] with w hw
  intro hm j
  simp only [hw j hm,sub_self,abs_zero,hp.le]

end Mom101.Escape.Jet
