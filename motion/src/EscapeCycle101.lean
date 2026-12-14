import EscapePool101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet

namespace Pack
variable {Y : Type} [MeasurableSpace Y] {ρ : Kernel Pt (Fin 4 → Y)} [IsFiniteKernel ρ]
    {γ : Measure (Fin 4 → Y)} {z : Pt}


lemma all {P : Y × Y → Prop} (h : ∀ i, ∀ᵐ p ∂γ.map (edge i), P p) :
    ∀ᵐ p ∂edges γ, P p := by
  simp only [edges,four,ae_add_measure_iff]
  exact ⟨⟨h 0,h 1⟩,h 2,h 3⟩

lemma mass (m : γ ≠ 0) : edges γ ≠ 0 := by
  have a : γ Set.univ ≠ 0 := by simpa using m
  intro bad
  have b := congrArg (fun μ : Measure (Y × Y) => μ Set.univ) bad
  simp [edges,four,Measure.add_apply,Measure.map_apply (me _),a] at b

lemma frequent {P : Y → Prop} (mp : MeasurableSet {y | P y})
    (hit : 0 < edges γ {i | P i.1}) : ∃ i, 0 < γ {w | P (w i)} := by
  by_contra! bad
  have e (i : Fin 4) : γ.map (edge i) {p | P p.1} = 0 := by
    rw [Measure.map_apply (me i) (show MeasurableSet {p : Y × Y | P p.1} from mp.preimage measurable_fst)]
    exact le_bot_iff.mp (bad i)
  exact (ne_of_gt hit) (by simp [edges,four,Measure.add_apply,e])

def double (K : ℝ) := (K+K)+(K+K)

lemma mono {α : Type} [MeasurableSpace α] {m : Measure α}
    {μ : Fin 4 → Measure α} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ i, μ i ≤ ENNReal.ofReal K • m) :
    four μ ≤ ENNReal.ofReal (double K) • m := by
  simp only [double,ENNReal.ofReal_add (add_nonneg hk hk) (add_nonneg hk hk),
    ENNReal.ofReal_add hk hk,add_smul,four]
  exact add_le_add (add_le_add (h _) (h _)) (add_le_add (h _) (h _))

lemma map_mono {α : Type} [MeasurableSpace α] {m : Measure α}
    {K : ℝ} (hk : 0 ≤ K) {u : Y × Y → α} (mu : Measurable u)
    (h : ∀ i, (γ.map (edge i)).map u ≤ ENNReal.ofReal K • m) :
    (edges γ).map u ≤ ENNReal.ofReal (double K) • m := by
  simp only [edges,four,Measure.map_add _ _ mu]
  exact mono hk h

lemma rank_ae {P : Pt → Prop} {u : Y × Y → Pt} (mu : Measurable u)
    {r : (Fin 4 → Y) → Pt}
    (com : ∀ᵐ w ∂γ, ∀ i, u (edge i w) = r w)
    (h : ∀ᵐ z ∂γ.map r, P z) : ∀ᵐ p ∂edges γ, P (u p) := by
  apply all
  intro i
  apply ae_of_ae_map mu.aemeasurable
  rw [Measure.map_map mu (me i),
    Measure.map_congr (show u ∘ edge i =ᵐ[γ] r from
      com.mono (fun w hw => hw i))]
  exact h

lemma value {P : Y × Y → Prop} (mp : MeasurableSet {y | P y})
    (h : ∀ᵐ w ∂γ, ∀ i, P (edge i w)) : ∀ᵐ p ∂edges γ, P p :=
  all fun i => (ae_map_iff (me i).aemeasurable mp).mpr (h.mono fun _ hw => hw i)

end Pack
end Mom101.Escape.Jet
