import ApertureNimbusSector101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
variable {V' L' : Type} [MeasurableSpace L] [MeasurableSpace L']

theorem normalized {D : ℕ} (ν : ProbabilityMeasure L) {E : Set L} (me : MeasurableSet E)
    (h : 1 ≤ (D : ℝ≥0∞) * (ν : Measure L) E) :
    ∃ σ : ProbabilityMeasure L,
      (ν : Measure L).restrict E ≤ (σ : Measure L) ∧
      (σ : Measure L) ≤ (D : ℝ≥0∞) • (ν : Measure L) ∧ ∀ᵐ a ∂(σ : Measure L), a ∈ E := by
  let c := (ν : Measure L) E
  have p : c ≠ 0 := by
    intro z
    change 1 ≤ (D : ℝ≥0∞) * c at h
    simp [z] at h
  have q : c ≠ ∞ := measure_ne_top _ _
  have small : c⁻¹ ≤ (D : ℝ≥0∞) := by
    rw [ENNReal.inv_le_iff_le_mul (fun _ => p) (fun e => (q e).elim), mul_comm]
    exact h
  have big : 1 ≤ c⁻¹ := ENNReal.one_le_inv.mpr prob_le_one
  have prob : IsProbabilityMeasure (c⁻¹ • (ν : Measure L).restrict E) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel p q
  refine ⟨⟨_,prob⟩, ?_, ?_, Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem me)⟩
  · change (ν : Measure L).restrict E ≤ c⁻¹ • (ν : Measure L).restrict E
    intro B
    rw [Measure.smul_apply,smul_eq_mul]
    exact le_mul_of_one_le_left' big
  change c⁻¹ • (ν : Measure L).restrict E ≤ _
  intro B
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' small (Measure.restrict_le_self B)

theorem rectangle {D : ℕ} (ν : ProbabilityMeasure L) (η : ProbabilityMeasure (L × L))
    {E F : Set L} (me : MeasurableSet E) (mf : MeasurableSet F)
    (r : ∀ᵐ a ∂(η : Measure (L × L)), a ∈ E ×ˢ F)
    (h : (η : Measure (L × L)) ≤ (D : ℝ≥0∞) • (ν : Measure L).prod (ν : Measure L)) :
    ∃ σ τ : ProbabilityMeasure L,
      (σ : Measure L) ≤ (D : ℝ≥0∞) • (ν : Measure L) ∧
      (τ : Measure L) ≤ (D : ℝ≥0∞) • (ν : Measure L) ∧
      (∀ᵐ a ∂(σ : Measure L), a ∈ E) ∧ (∀ᵐ b ∂(τ : Measure L), b ∈ F) ∧
      (η : Measure (L × L)) ≤ (D : ℝ≥0∞) • (σ : Measure L).prod (τ : Measure L) := by
  have self := Measure.restrict_eq_self_of_ae_mem r
  have p := h (E ×ˢ F)
  rw [← Measure.restrict_apply_univ, self, Measure.smul_apply, smul_eq_mul, Measure.prod_prod,
    measure_univ] at p
  obtain ⟨σ,u,a,b⟩ := normalized ν me
    (p.trans (mul_le_mul_right (mul_le_of_le_one_right' prob_le_one) _))
  obtain ⟨τ,v,c,d⟩ := normalized ν mf
    (p.trans (mul_le_mul_right (mul_le_of_le_one_left' prob_le_one) _))
  refine ⟨σ,τ,a,c,b,d,?_⟩
  have sub := Measure.restrict_mono (Set.Subset.refl (E ×ˢ F)) h
  rw [self, Measure.restrict_smul, ← Measure.prod_restrict] at sub
  intro B
  refine (sub B).trans ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.prod_mono u v B) _

end
end Aperture101.Motion.Nimbus
