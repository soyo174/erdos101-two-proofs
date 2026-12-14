import EscapeLayer101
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

def Fits (R : Cloud Y) (η : Measure (Y × Y)) (l : C(Y,D →L[ℝ] ℝ)) (U V : C(Y,ℝ)) : Prop :=
  ∃ (a b d : D) (u v c : ℝ), 0 < η {i |
      U i.1 = l i.1 a + u * R.y i.1 + R.x i.1 * (l i.1 d + c * R.y i.1) ∧
      V i.1 = l i.1 b + v * R.y i.1 + R.y i.1 * (l i.1 d + c * R.y i.1)}

omit [ProperSpace D] [BorelSpace D] [MeasurableSpace D] [CompactSpace Y]
     [Nonempty Y] [SecondCountableTopology Y] [BorelSpace Y] in
lemma Fits.ascend {R : Cloud Y} {η δ : Measure (Y × Y)}
    {U V : C(Y,ℝ)} {e : D →L[ℝ] ℝ}
    (q : Fits R δ (lower l e) U V) (le : δ ≤ η) :
    Fits R η l U V := by
  obtain ⟨a,b,d,u,v,c,h⟩ := q
  exact ⟨a.val,b.val,d.val,u,v,c,h.trans_le (le _)⟩

/-- Conditional synchronized rows suffice.  In particular no global
hyperplane nonconcentration, preassigned rank or common position of the
minimal flag is required. -/
theorem Chart.by_flags {n : ℕ} {R : Cloud Y} (h : Chart R.x l P)
    (η : Measure (Y × Y)) (mass : η ≠ 0) (K : ℝ) (hk : R.K ≤ K)
    (pair : η ≤ ENNReal.ofReal K • R.ν.prod R.ν)
    (area : η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ i ∂η, Nonempty (Sight.Chart R.rank (R.rank (R.point i))))
    (U V : C(Y,ℝ)) (G : Pt → D) (κ : Kernel Pt Y) [IsFiniteKernel κ]
    (L : Layer (R.rank ∘ R.point) Prod.fst (fun i => V i.1 - R.cross i * U i.1)
      η R.x l κ G) (dim : Module.finrank ℝ D = n) :
    Fits R η l U V := by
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
      exact fail (q.ascend sub)
    apply fail
    apply h.cloud η mass K hk pair area ch U V G L.mg L.eq κ L.raw
    filter_upwards [L.flags,diff,sampled (R.mf.comp R.mp) measurable_fst L.raw] with z f d m
    exact ⟨f.rows m,d⟩

/-- End-to-end flag version of Chart.cloud. The conditional input uses one
joint row at a time. All events used to desingularize are Borel. -/
theorem Chart.synchronized {R : Cloud Y} (h : Chart R.x l P)
    (η : Measure (Y × Y)) (mass : η ≠ 0) (K : ℝ) (hk : R.K ≤ K)
    (pair : η ≤ ENNReal.ofReal K • R.ν.prod R.ν)
    (area : η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ i ∂η, Nonempty (Sight.Chart R.rank (R.rank (R.point i))))
    (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂η, l i.1 (G (R.rank (R.point i))) = V i.1 - R.cross i * U i.1)
    (β : Kernel Pt Y) [IsFiniteKernel β]
    (raw : volume ⊗ₘ β = η.map (fun i => (R.rank (R.point i),i.1)))
    (rows : ∀ᵐ z ∂volume, ∃ ρ : Measure (Fin 4 → Y),
      (∀ s, MeasurableSet s → β z s ≠ 0 → ∃ i, ρ {w | w i ∈ s} ≠ 0) ∧
      (∀ i, ρ.map (fun w => w i) ≪ β z) ∧
      ρ.map (fun w => (w 0,w 1)) ≪ (β z).prod (β z) ∧
      (∀ (d : D) i j, ∀ᵐ w ∂ρ, l (w i) d = 0 → l (w j) d = 0) ∧
      ∀ᵐ w ∂ρ, Function.Injective (fun i => R.x (w i)) ∧
        ∀ d : D, ∃ b c : ℝ, ∀ i, l (w i) d = b + R.x (w i) * c) :
    Fits R η l U V := by
  refine h.by_flags η mass K hk pair area ch U V G β ⟨raw,eq,mg,?_⟩ rfl
  have ac : η.map (R.rank ∘ R.point) ≪ volume :=
    (Measure.absolutelyContinuous_of_le area).trans Measure.smul_absolutelyContinuous
  filter_upwards [ac.ae_le rows] with z hz
  obtain ⟨ρ,hp,ha,hc,hs,hr⟩ := hz
  exact Flags.of_rows ρ hp ha hc hs hr

end Mom101.Escape.Jet
