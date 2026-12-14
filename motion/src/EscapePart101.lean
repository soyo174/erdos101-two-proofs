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

/-- The coefficient equation is only needed simultaneously on a positive
submeasure. In particular the flags can be taken on the original joint law. -/
theorem Chart.part {R : Cloud Y} (h : Chart R.x l P)
    (γ : Measure (Fin 4 → Y)) [IsFiniteMeasure γ] 
    (line : ∀ᵐ w ∂γ, orient R w) (K : ℝ) (hk : R.K ≤ K)
    (pair : ∀ i j : Fin 4, i ≠ j →
      let η := γ.map (fun w => (w i,w j))
      η ≤ ENNReal.ofReal K • R.ν.prod R.ν ∧
      η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ z ∂γ.map (pos R), Nonempty (Sight.Chart R.rank z))
    (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : 0 < γ {w | ∀ i, l (w i) (G (pos R w)) = V (w i) - R.cross (w 0,w 1) * U (w i)})
    (aff : ∀ᵐ w ∂γ, ∀ d : D, ∃ b c : ℝ, ∀ i, l (w i) d = b + R.x (w i) * c)
    (sync : ∀ ρ : Kernel Pt (Fin 4 → Y), ∀ [IsFiniteKernel ρ],
      volume ⊗ₘ ρ = γ.map (fun w => (pos R w,w)) →
      ∀ᵐ z ∂volume, ∀ (d : D) i j, ∀ᵐ w ∂ρ z, l (w i) d = 0 → l (w j) d = 0) :
    ∃ (a b d : D) (u v c : ℝ) (i : Fin 4), 0 < γ {w |
      U (w i) = l (w i) a + u * R.y (w i) + R.x (w i) * (l (w i) d + c * R.y (w i)) ∧
      V (w i) = l (w i) b + v * R.y (w i) + R.y (w i) * (l (w i) d + c * R.y (w i))} := by
  let S := {w : Fin 4 → Y | ∀ i, l (w i) (G (pos R w)) =
      V (w i) - R.cross (w 0,w 1) * U (w i)}
  have ms : MeasurableSet S := by
    have m := pos_ms R
    have er : Measurable (fun w : Fin 4 → Y => R.cross (w 0,w 1)) :=
      R.mc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    unfold S
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_eq_fun
      (show Measurable (fun w : Fin 4 → Y => l (w i) ((G ∘ pos R) w)) by fun_prop)
      ((V.continuous.measurable.comp (measurable_pi_apply _)).sub
        (er.mul (U.continuous.measurable.comp (measurable_pi_apply _))))
  let δ := γ.restrict S
  have cmp : δ ≤ γ := Measure.restrict_le_self
  have mass : δ ≠ 0 := mt Measure.restrict_eq_zero.mp eq.ne'
  have mp := R.mf.comp R.mp
  have budget (i j : Fin 4) (ne : i ≠ j) :
      let η := δ.map (fun w => (w i,w j))
      η ≤ ENNReal.ofReal K • R.ν.prod R.ν ∧
      η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume := by
    have le := Measure.map_mono cmp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact ⟨le.trans (pair i j ne).1,(Measure.map_mono le mp).trans (pair i j ne).2⟩
  have t := (Measure.absolutelyContinuous_of_le (Measure.map_mono cmp (pos_ms R))).ae_le ch
  have sub_sync : ∀ ρ : Kernel Pt (Fin 4 → Y), ∀ [IsFiniteKernel ρ],
      volume ⊗ₘ ρ = δ.map (fun w => (pos R w,w)) →
      ∀ᵐ z ∂volume, ∀ (d : D) i j, ∀ᵐ w ∂ρ z, l (w i) d = 0 → l (w j) d = 0 := by
    intro ρ fin raw
    obtain ⟨κ,fk,hr⟩ := construct (zero_lt_one.trans_le (R.big.trans hk)) (pair 0 1 (by decide)).2
    have m : MeasurableSet ((Prod.snd : Pt × (Fin 4 → Y) → _) ⁻¹' S) := ms.preimage measurable_snd
    have c : volume ⊗ₘ cut κ m = δ.map (fun w => (pos R w,w)) :=
      cut_raw m (pos_ms R) measurable_id' hr
    filter_upwards [kernel_unique (raw.trans c.symm),sync κ hr] with z hz hq
    rw [hz,cut_apply]
    exact fun d i j => ae_restrict_of_ae (hq d i j)
  obtain ⟨a,b,d,u,v,c,i,hit⟩ := h.quartet δ mass (ae_restrict_of_ae line)
    K hk budget t U V G mg (ae_restrict_mem ms) (ae_restrict_of_ae aff) sub_sync
  exact ⟨a,b,d,u,v,c,i,hit.trans_le (cmp _)⟩

end Mom101.Escape.Jet
