import EscapeReal101
import Mathlib.MeasureTheory.Measure.Portmanteau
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

/- Positive mass at an exact common fit gives a fixed reciprocal
lower bound valid at every (eventually fixed) tolerance. -/
omit [Nonempty Y] [CompactSpace Y] in
lemma contact {ι : Type} {F : Filter ι}
    {γ : ProbabilityMeasure (Fin 4 → Y)} {μ : ι → ProbabilityMeasure (Fin 4 → Y)}
    (lim : Tendsto μ F (𝓝 γ))
    {p q u v : Y → ℝ} (mp : Continuous p) (mq : Continuous q)
    (mu : Continuous u) (mv : Continuous v) {i : Fin 4}
    (h : 0 < (γ : Measure (Fin 4 → Y)) {w | p (w i) = u (w i) ∧ q (w i) = v (w i)}) :
    ∃ B : ℕ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F,
      (B : ENNReal)⁻¹ < (μ n : Measure (Fin 4 → Y)) {w |
        (-ε ≤ p (w i)-u (w i) ∧ p (w i)-u (w i) ≤ ε) ∧
        (-ε ≤ q (w i)-v (w i) ∧ q (w i)-v (w i) ≤ ε)} := by
  obtain ⟨B,hB⟩ := ENNReal.exists_inv_nat_lt h.ne'
  have bp : B ≠ 0 := by intro e; simp [e] at hB
  refine ⟨B,Nat.pos_of_ne_zero bp,fun ε he => ?_⟩
  let A := {w : Fin 4 → Y | |p (w i)-u (w i)| < ε ∧ |q (w i)-v (w i)| < ε}
  have oa : IsOpen A := (isOpen_lt ((mp.sub mu).abs.comp (continuous_apply i))
    (continuous_const (y := ε))).inter
      (isOpen_lt ((mq.sub mv).abs.comp (continuous_apply i)) (continuous_const (y := ε)))
  have l : (↑B : ENNReal)⁻¹ < (γ : Measure (Fin 4 → Y)) A := by
    refine hB.trans_le (measure_mono fun w hw => ?_)
    obtain ⟨a,b⟩ := hw
    simp [A,a,b,he]
  filter_upwards [eventually_lt_of_lt_liminf
    (l.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim oa))] with n hn
  exact hn.trans_le (measure_mono fun w hw =>
    ⟨abs_le.mp (le_of_lt hw.1),abs_le.mp (le_of_lt hw.2)⟩)

end Mom101.Escape.Jet
