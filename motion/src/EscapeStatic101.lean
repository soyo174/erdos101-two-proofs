import EscapeFlagExit101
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


theorem Chart.static {R : Cloud Y} (h : Chart R.x l P)
    (η : Measure (Y × Y)) (mass : η ≠ 0) (K : ℝ) (hk : R.K ≤ K)
    (pair : η ≤ ENNReal.ofReal K • R.ν.prod R.ν)
    (area : η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ i ∂η, Nonempty (Sight.Chart R.rank (R.rank (R.point i))))
    (V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂η, l i.1 (G (R.rank (R.point i))) = V i.1)
    (β : Kernel Pt Y) [IsFiniteKernel β]
    (raw : volume ⊗ₘ β = η.map (fun i => (R.rank (R.point i),i.1)))
    (good : ∀ᵐ z ∂η.map (R.rank ∘ R.point), Rows (β z) R.x l ∧ Diffuse (β z) l P) :
    ∃ (a : D) (c : ℝ), 0 < η {i | V i.1 = l i.1 a + c * R.y i.1} := by
  obtain ⟨T,J⟩ := R.asPool η K hk pair area
  have ac : η.map (R.rank ∘ R.point) ≪ volume :=
    (Measure.absolutelyContinuous_of_le area).trans Measure.smul_absolutelyContinuous
  have base : Chart T.x l P := by rw [J.label]; exact h
  have charts : ∀ᵐ i ∂T.μ, Nonempty (Sight.Chart R.rank (T.Γ i)) :=
    (J.ae (fun _ _ z => Nonempty (Sight.Chart R.rank z))).mpr ch
  have rows : ∀ᵐ z ∂T.μ.map T.Γ, Rows (T.labels z) T.x l ∧ Diffuse (T.labels z) l P := by
    rw [J.image,J.label]
    filter_upwards [ac.ae_le (kernel_unique (J.raw.trans raw.symm)),good] with z hz e
    rw [hz]; exact e
  have : (ae T.μ).NeBot := ae_neBot.mpr (J.retained mass)
  have eq' : ∀ᵐ i ∂T.μ, l i.1 (G (T.Γ i)) = V i.1 -
      T.s i.1 i.2 * (0 : C(Y,ℝ)) i.1 :=
    J.lift l 0 V G (by simpa using eq)
  obtain ⟨_,⟨row,dif⟩,p⟩ := (ae_of_ae_map T.gm.aemeasurable
    (rows.and (base.exits J.nz charts J.my 0 V G mg eq'))).exists
  obtain ⟨a,c,q⟩ := (p row dif).2 rfl
  refine ⟨a,c,(J.positive (fun i _ _ => V i = l i a + c * R.y i)).mp
    (q.trans_le (measure_mono_ae ?_))⟩
  filter_upwards [eq'] with i ei hi
  change G (T.Γ i) = c • P (move (T.x i.1) (T.y i.1) (T.s i.1 i.2)) + a at hi
  change V i.1 = l i.1 a + c * R.y i.1
  rw [← J.ord]
  rw [hi,map_add,map_smul,base i.1] at ei
  simp only [smul_eq_mul,ContinuousMap.zero_apply,mul_zero,sub_zero,lvl,move] at ei
  linarith

theorem Chart.by_static {n : ℕ} {R : Cloud Y} (h : Chart R.x l P)
    (η : Measure (Y × Y)) (mass : η ≠ 0) (K : ℝ) (hk : R.K ≤ K)
    (pair : η ≤ ENNReal.ofReal K • R.ν.prod R.ν)
    (area : η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ i ∂η, Nonempty (Sight.Chart R.rank (R.rank (R.point i))))
    (V : C(Y,ℝ)) (G : Pt → D) (κ : Kernel Pt Y) [IsFiniteKernel κ]
    (L : Layer (R.rank ∘ R.point) Prod.fst (fun i => V i.1)
      η R.x l κ G) (dim : Module.finrank ℝ D = n) :
    ∃ (a : D) (c : ℝ), 0 < η {i | V i.1 = l i.1 a + c * R.y i.1} := by
  induction n using Nat.strong_induction_on generalizing D η κ with
  | h n ih =>
    by_contra fail
    have diff : ∀ᵐ z ∂η.map (R.rank ∘ R.point), Diffuse (κ z) l P := by
      apply h.stop L.flags
      intro f mf e kill ne
      have ac : η.map (R.rank ∘ R.point) ≪ volume :=
        (Measure.absolutelyContinuous_of_le area).trans Measure.smul_absolutelyContinuous
      apply L.trim (R.mf.comp R.mp) measurable_fst ac f mf e
      intro δ sub ρ fin b bl
      by_contra nz
      have : FiniteDimensional ℝ D := .of_locallyCompactSpace ℝ
      have : ProperSpace e.ker := FiniteDimensional.proper ℝ _
      have lt : Module.finrank ℝ e.ker < n := dim ▸ drop_size ne
      have q := ih _ lt (h.lower kill) δ nz (sub.trans pair)
        ((Measure.map_mono sub (R.mf.comp R.mp)).trans area)
        ((Measure.absolutelyContinuous_of_le sub).ae_le ch) b ρ bl rfl
      obtain ⟨a,c,w⟩ := q
      exact fail ⟨a.val,c,w.trans_le (sub _)⟩
    apply fail
    apply h.static η mass K hk pair area ch V G L.mg L.eq κ L.raw
    filter_upwards [L.flags,diff,sampled (R.mf.comp R.mp) measurable_fst L.raw] with z f d m
    exact ⟨f.rows m,d⟩

end Mom101.Escape.Jet
