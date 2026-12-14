import ApertureNimbusPanel101
import RectArea101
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
open Meridian (Role name)
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i j : Fin 4}
variable {x y : C(L,ℝ)} {d : ℕ}
open Burst.Meter (facade trio)

def Paid (C : Cloud L) (K : ℝ) (η : Measure (L × L)) : Prop :=
  η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
    η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume

omit [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem Paid.mono {C : Cloud L} {K K' : ℝ} {η : Measure (L × L)}
    (p : Paid C K η) (h : K ≤ K') : Paid C K' η := by
  have y {T : Type} [MeasurableSpace T] (μ : Measure T) :
      ENNReal.ofReal K • μ ≤ ENNReal.ofReal K' • μ := by
    intro E
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  exact ⟨p.1.trans (y _),p.2.trans (y _)⟩

namespace Panel
variable [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
  (u : Season A ss tt f) (C : Cloud L) (v : C.ν = u.ν) (cx : C.x = x)
include p v cx

theorem ticket (lo : i < j) :
    (∃ K : ℝ, C.K ≤ K ∧ Paid C K ((u.γ : Measure (Fin 4 → L)).map (two i j))) ∧
    (∃ K : ℝ, C.K ≤ K ∧ Paid C K ((u.γ : Measure (Fin 4 → L)).map (two j i))) := by
  have q := u.dominates lo p.positive
    (A.more (A.both (A.both p.regular (p.large 1)) p.dense)
      (fun _ a => ⟨a.1.1.1, a.1.2, a.2⟩))
  obtain ⟨m,h⟩ := u.split lo x
    (A.more (A.both (A.both p.regular p.length) p.labels)
      (fun _ a => ⟨a.1.1.1,a.1.2,fun _ b => (a.2 _ b).1⟩))
  let E := {a | x a ≤ m - 1/4}
  let F := {a | m + 1/4 ≤ x a}
  have me : MeasurableSet E := (isClosed_le x.continuous continuous_const).measurableSet
  have mf : MeasurableSet F := (isClosed_le continuous_const x.continuous).measurableSet
  obtain ⟨σ,τ,r,s,a,b,z⟩ := rectangle u.ν (u.η i j) me mf h q
  rw [← v, ← ENNReal.ofReal_natCast] at r s
  rw [← ENNReal.ofReal_natCast,Season.η,ProbabilityMeasure.toMeasure_map] at z
  have low : ∀ᵐ u ∂(σ : Measure L), C.x u ≤ m - 1/4 := cx.symm ▸ a
  have high : ∀ᵐ u ∂(τ : Measure L), m + 1/4 ≤ C.x u := cx.symm ▸ b
  have dp : 0 < (D : ℝ) := by exact_mod_cast p.positive
  constructor
  · exact C.budget σ τ _ dp (by norm_num : 0 < (1:ℝ)/4) r s low high (Or.inl z)
  have z' := Measure.map_mono z measurable_swap
  rw [Measure.map_map measurable_swap (continuous_two _ _).measurable,
    Measure.map_smul,Measure.prod_swap] at z'
  exact C.budget σ τ _ dp (by norm_num : 0 < (1:ℝ)/4) r s low high (Or.inr z')

theorem budget :
    ∃ K : ℝ, C.K ≤ K ∧ ∀ i j : Fin 4, i ≠ j →
      Paid C K ((u.γ : Measure (Fin 4 → L)).map (two i j)) := by
  have one (i j : Fin 4) : ∃ K : ℝ, i ≠ j →
      Paid C K ((u.γ : Measure (Fin 4 → L)).map (two i j)) := by
    rcases lt_trichotomy i j with h|h|h
    · obtain ⟨K,_,z⟩ := (p.ticket u C v cx h).1
      exact ⟨_,fun _ => z⟩
    · exact ⟨0,fun n => (n h).elim⟩
    obtain ⟨K,_,z⟩ := (p.ticket u C v cx h).2
    exact ⟨_,fun _ => z⟩
  choose k hk using one
  obtain ⟨K,cap⟩ := (Set.finite_range (fun p : Fin 4 × Fin 4 => k p.1 p.2)).bddAbove
  exact ⟨max C.K K,le_max_left _ _, fun i j n =>
    (hk i j n).mono (le_max_of_le_right (cap ⟨(i,j),rfl⟩))⟩

end Panel

end
end Aperture101.Motion.Nimbus
