import EscapeCouple101
import EscapeLift101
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

theorem Chart.coupled (h : Chart L.x l P)
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1)
    (mass : L.μ ≠ 0)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ a b : Four D, 0 < L.μ {i |
      U i.1 = formula l L.x L.y i.1 a ∧ V i.1 = formula l L.x L.y i.1 b} := by
  have : FiniteDimensional ℝ D := FiniteDimensional.of_locallyCompactSpace ℝ
  let y := Classical.arbitrary Y
  let m := l y
  have : ProperSpace (Chart.W m) := FiniteDimensional.proper ℝ _
  exact (Chart.canonical L.x l P m (h.last y) h).coupled nz ch my U V G mg eq mass good
end Mom101.Escape.Jet
