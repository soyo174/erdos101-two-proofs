import EscapeQuartet101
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

namespace Pack
variable {γ : Measure (Fin 4 → Y)} {R : Cloud Y}


omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] in
lemma pos_ms (R : Cloud Y) : Measurable (pos R) :=
  (R.mf.comp R.mp).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

lemma construct {K : ℝ} (hk : 0 < K) [IsFiniteMeasure γ]
    (h : (γ.map (fun w => (w 0,w 1))).map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume) :
    ∃ ρ : Kernel Pt (Fin 4 → Y), IsFiniteKernel ρ ∧
      volume ⊗ₘ ρ = γ.map (fun w => (pos R w,w)) := by
  rw [Measure.map_map (R.mf.comp R.mp) ((measurable_pi_apply _).prodMk
    (measurable_pi_apply _))] at h
  let μ := γ.map (fun w => (pos R w,w))
  have b : μ.fst ≤ ENNReal.ofReal K • volume := by
    rw [Measure.fst,show μ = _ from rfl,
      Measure.map_map measurable_fst ((pos_ms R).prodMk measurable_id')]
    exact h
  obtain ⟨ρ,f,_,q⟩ := overArea μ hk.le b
  exact ⟨ρ,f,q⟩

omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] in
lemma measured {U V : C(Y,ℝ)} {G : Pt → D} (mg : Measurable G)
    (line : ∀ᵐ w ∂γ, orient R w)
    (eq : ∀ᵐ w ∂γ, ∀ i, l (w i) (G (pos R w)) = V (w i) - R.cross (w 0,w 1) * U (w i)) :
    ∀ᵐ p ∂edges γ, l p.1 (G (R.rank (R.point p))) = V p.1 - R.cross p * U p.1 := by
  apply value
  · have m := R.mf.comp R.mp
    have n := R.mc
    have a : Measurable (fun q : Y × Y => l q.1 ((G ∘ (R.rank ∘ R.point)) q)) := by
      have mc := mg.comp m
      fun_prop
    exact measurableSet_eq_fun a (by fun_prop)
  filter_upwards [line,eq] with w how e i
  change l (w i) (G ((R.rank ∘ R.point) (edge i w))) =
    V (w i) - R.cross (w i,w (next i)) * U (w i)
  rw [how.same i,(how.slope _ _ (distinct i)).1,e i]

end Pack
end Mom101.Escape.Jet
