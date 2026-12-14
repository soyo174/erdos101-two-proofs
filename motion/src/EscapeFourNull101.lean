import EscapeNoHide101
import EscapeReal101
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
theorem Chart.four_null {R : Cloud Y} (h : Chart R.x l P)
    (γ : Measure (Fin 4 → Y)) [IsFiniteMeasure γ]
    (line : ∀ᵐ w ∂γ, orient R w) (K : ℝ) (hk : R.K ≤ K)
    (pair : ∀ i j : Fin 4, i ≠ j →
      let η := γ.map (fun w => (w i,w j))
      η ≤ ENNReal.ofReal K • R.ν.prod R.ν ∧
      η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ z ∂γ.map (pos R), Nonempty (Sight.Chart R.rank z))
    (aff : ∀ᵐ w ∂γ, ∀ d : D, ∃ b c : ℝ, ∀ i, l (w i) d = b + R.x (w i) * c)
    (ρ : Kernel Pt (Fin 4 → Y)) [IsFiniteKernel ρ]
    (hr : volume ⊗ₘ ρ = γ.map (fun w => (pos R w,w)))
    (sync : ∀ᵐ z ∂volume, ∀ (d : D) i j, ∀ᵐ w ∂ρ z, l (w i) d = 0 → l (w j) d = 0)
    (clear : ∀ (a : D), a ≠ 0 → ∀ c : ℝ, R.ν {v | l v a = c * R.y v} = 0) :
    ∀ᵐ z ∂volume, ∀ (d : D), d ≠ 0 → ∀ i, ρ z {w | l (w i) d = 0} = 0 := by
  have kp := zero_lt_one.trans_le (R.big.trans hk)
  have kp' : R.K ≤ double K := hk.trans (by unfold double; linarith)
  have mp := R.mf.comp R.mp
  have b := pair 0 1 (by decide)
  have com : ∀ᵐ w ∂γ, ∀ i, (R.rank ∘ R.point) (edge i w) = pos R w :=
    line.mono fun _ hw => hw.same
  have meas : (edges γ).map (R.rank ∘ R.point) ≤ ENNReal.ofReal (double K) • volume :=
    Pack.map_mono kp.le mp (fun i => (pair _ _ (distinct i)).2)
  have ref : edges γ ≤ ENNReal.ofReal (double K) • R.ν.prod R.ν :=
    Pack.mono kp.le (fun i => (pair _ _ (distinct i)).1)
  have flags : ∀ᵐ z ∂volume, Flags (pool ρ z) R.x l := by
    have ctl := R.conditional γ ρ hr kp b.1
    filter_upwards [sync,ctl,at_fiber (pos_ms R) hr (line.and aff)] with z a g p
    exact Flags.of_rows (ρ z) (fun _ ms => (gate ms).mp) (dominated ρ z) (strong ρ z g) a
      (p.mono (fun _ hw => ⟨hw.1.inj,hw.2⟩))
  have q := h.nohide _ _ kp' ref meas
    (rank_ae (P := fun z => Nonempty (Sight.Chart R.rank z)) mp com ch)
    (pool ρ) (raw mp (pos_ms R) hr com) flags clear
  filter_upwards [q] with z hz d nd i
  have ms : MeasurableSet {y | l y d = 0} :=
    measurableSet_eq_fun (l.continuous.clm_apply continuous_const).measurable measurable_const
  have hit := dominated ρ z i (hz d nd)
  rw [Measure.map_apply (measurable_pi_apply i) ms] at hit
  exact hit

end Mom101.Escape.Jet
