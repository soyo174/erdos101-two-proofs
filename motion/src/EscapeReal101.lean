import EscapeBuild101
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

/-- All four roles use one joint marked law. The area disintegration,
conditional reference bound, pooling, and the descent to a nonsingular
flag on a positive branch are performed here. -/
theorem Chart.quartet {R : Cloud Y} (h : Chart R.x l P)
    (γ : Measure (Fin 4 → Y)) [IsFiniteMeasure γ] (nz : γ ≠ 0)
    (line : ∀ᵐ w ∂γ, orient R w) (K : ℝ) (hk : R.K ≤ K)
    (pair : ∀ i j : Fin 4, i ≠ j →
      let η := γ.map (fun w => (w i,w j))
      η ≤ ENNReal.ofReal K • R.ν.prod R.ν ∧
      η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ z ∂γ.map (pos R), Nonempty (Sight.Chart R.rank z))
    (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ w ∂γ, ∀ i, l (w i) (G (pos R w)) = V (w i) - R.cross (w 0,w 1) * U (w i))
    (aff : ∀ᵐ w ∂γ, ∀ d : D, ∃ b c : ℝ, ∀ i, l (w i) d = b + R.x (w i) * c)
    (sync : ∀ ρ : Kernel Pt (Fin 4 → Y), ∀ [IsFiniteKernel ρ],
      volume ⊗ₘ ρ = γ.map (fun w => (pos R w,w)) →
      ∀ᵐ z ∂volume, ∀ (d : D) i j, ∀ᵐ w ∂ρ z, l (w i) d = 0 → l (w j) d = 0) :
    ∃ (a b d : D) (u v c : ℝ) (i : Fin 4), 0 < γ {w |
      U (w i) = l (w i) a + u * R.y (w i) + R.x (w i) * (l (w i) d + c * R.y (w i)) ∧
      V (w i) = l (w i) b + v * R.y (w i) + R.y (w i) * (l (w i) d + c * R.y (w i))} := by
  have kp := zero_lt_one.trans_le (R.big.trans hk)
  have kp' : R.K ≤ double K := hk.trans (by unfold double; linarith)
  have mp := R.mf.comp R.mp
  have b := pair 0 1 (by decide)
  obtain ⟨ρ,fin,hr⟩ := construct kp b.2
  have com : ∀ᵐ w ∂γ, ∀ i, (R.rank ∘ R.point) (edge i w) = pos R w :=
    line.mono fun _ hw => hw.same
  have meas : (edges γ).map (R.rank ∘ R.point) ≤ ENNReal.ofReal (double K) • volume :=
    Pack.map_mono kp.le mp (fun i => (pair _ _ (distinct i)).2)
  have ref : edges γ ≤ ENNReal.ofReal (double K) • R.ν.prod R.ν :=
    Pack.mono kp.le (fun i => (pair _ _ (distinct i)).1)
  apply readout
  refine h.synchronized _ (mass nz) _ kp' ref meas
    (rank_ae (P := fun z => Nonempty (Sight.Chart R.rank z)) mp com ch)
    U V G mg (measured mg line eq) (pool ρ) (raw mp (pos_ms R) hr com) ?_
  have ctl := R.conditional γ ρ hr kp b.1
  filter_upwards [sync ρ hr,ctl,at_fiber (pos_ms R) hr (line.and aff)] with z a g p
  exact ⟨ρ z,fun _ ms => (gate ms).mp,dominated ρ z,strong ρ z g,a,
    p.mono (fun _ hw => ⟨hw.1.inj,hw.2⟩)⟩

end Mom101.Escape.Jet
