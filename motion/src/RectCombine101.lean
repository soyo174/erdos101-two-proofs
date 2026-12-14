import RectStep101
import RectDirection101

/-! A single null set and slow schedule, before any choice of scalar test.
No import of the downstream moment or probability code. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

variable {Ω : Set Pt} {C : ℝ} {μ τ : ℕ → Measure Pt} {z : Pt} {r : ℕ → ℝ}

structure Ready (P : Plan Ω C μ τ z r) (k : ℕ → ℕ) : Prop where
  loss : Tendsto (fun j => (P.family (k j) j).loss) atTop (𝓝 0)
  tips : Tendsto (fun j => (P.family (k j) j).tips) atTop (𝓝 0)
  x : ∀ j, (P.family (k j) j).X = (P.family 0 j).X
  y : ∀ j, (P.family (k j) j).Y = (P.family 0 j).Y

theorem schedule (h : Calibrated μ τ z) (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ {U : Set Pt} {c : ℝ} (P : Plan U c μ τ z r), Ready P k := by
  obtain ⟨k,hk,sk⟩ := h r hr
  refine ⟨k,hk,?_⟩
  intro U c P
  have s := P.sheet.small.add (sk.const_mul P.sheet.M)
  rw [mul_zero,add_zero] at s
  let A (n : ℕ) := P.family (k n) n
  have e (n : ℕ) : 0 ≤ (A n).loss := integral_nonneg (A n).gap_pos
  have t (n : ℕ) : 0 ≤ (A n).tips :=
    mul_nonneg (A n).s.pos (add_nonneg measureReal_nonneg measureReal_nonneg)
  exact ⟨squeeze_zero e (fun n => (le_add_of_nonneg_right (t n)).trans
            (P.sheet.cost (k n) n)) s,
    squeeze_zero t (fun n => (le_add_of_nonneg_left (e n)).trans
            (P.sheet.cost (k n) n)) s,
    fun n => P.sameX (k n) n, fun n => P.sameY (k n) n⟩

variable {A J : Type} [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
    {m : Measure (A × ℝ)} [IsFiniteMeasure m] [m.WeaklyRegular]
    {B K : ℝ} {θ : A × ℝ → ℝ}

/-- Select the step sequence before the center, the radii after the center,
and the common schedule before any plan, direction, or scalar test. The last
clause is the error tolerance for the direction bill in Plan.dir. -/
theorem collect {Γ : A × ℝ → Pt} (hΓ : Measurable Γ)
    (hb : 0 ≤ B) (hθ : Integrable θ m) (bθ : ∀ᵐ z ∂m, θ z ∈ Icc 0 B)
    (domain : ∀ᵐ z ∂m, z.2 ∈ Icc (0:ℝ) 1)
    (σ : Step A B → Measure Pt) [∀ s, IsFiniteMeasure (σ s)]
    (β : Pt → Measure J) [∀ z, IsFiniteMeasure (β z)] (kp : 0 ≤ K)
    (bound : ∀ᵐ z ∂volume, (β z).real univ ≤ K)
    (hi : ∀ f, LocallyIntegrable (observe β f)) :
    ∃ s : ℕ → Step A B, ∀ᵐ z ∂volume,
      ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop (𝓝 0) →
        ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
          (∀ {U : Set Pt} {c : ℝ}
            (P : Plan U c (fun j => stepMeasure m θ Γ (s j)) (fun j => σ (s j)) z r),
            Ready P k) ∧
          (∀ D V : C(J,Pt), (∀ᵐ a ∂β z, D a = V a) →
            ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
              ∀ j, (∫ t in Metric.closedBall z (r j), ∫ a, ‖D a - V a‖ ∂β t) =
                ε j * (r j)^2) := by
  obtain ⟨s,hs⟩ := partition_centers hΓ hb hθ bθ domain σ
  refine ⟨s,?_⟩
  filter_upwards [hs,direction β kp bound hi] with z hz hd
  intro r pos small
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨small,Eventually.of_forall pos⟩
  obtain ⟨k,hk,ready⟩ := schedule hz hr
  exact ⟨k,hk,ready,fun D V he => hd D V he r pos small⟩

end
end Rect101.Shift
