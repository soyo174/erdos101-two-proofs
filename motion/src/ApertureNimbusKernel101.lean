import ApertureNimbusSpray101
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
variable {J : Type} [Finite J]
  {B : ℕ} {θ α r : ℝ}
open ProbabilityTheory

/- If every disjoint finite measurable choice has small joint mass, then
the set where any one of countably many tests has large conditional mass
is small, even though the successful test may vary with the point. -/
omit [MetricSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem conditional_cost (μ : Measure (Row L)) {π : Row L → Plane}
    (mp : Measurable π) {F : Plane → Plane} (mf : Measurable F)
    {ρ : Kernel Plane (Row L)} [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = μ.map (fun w => (F (π w),w)))
    (T : ℕ → Set (Row L)) (mt : ∀ k, MeasurableSet (T k)) {b : ℝ≥0∞}
    (h : ∀ n : ℕ, ∀ S : Fin n → Set Plane, (∀ k, MeasurableSet (S k)) →
      Pairwise (fun k l => Disjoint (S k) (S l)) →
        μ (colors π S (fun k => T k.val)) ≤ b)
    (a : ℝ≥0∞) : a * volume (⋃ k, {z | a < ρ z (T k)}) ≤ b := by
  let S (k : ℕ) := {z | a < ρ z (T k)}
  have ms (k) : MeasurableSet (S k) :=
    measurableSet_lt measurable_const (ρ.measurable_coe (mt k))
  let H (n : ℕ) := ⋃ k : Fin n, disjointed S k.val
  have mono : Monotone H := by
    intro n m le z zm
    obtain ⟨k,b⟩ := mem_iUnion.mp zm
    exact mem_iUnion.mpr ⟨k.castLE le,b⟩
  have eq : (⋃ k, S k) = ⋃ n, H n := by
    rw [← iUnion_disjointed (f:=S)]
    ext z
    constructor
    · intro zm
      obtain ⟨k,g⟩ := mem_iUnion.mp zm
      exact mem_iUnion.mpr ⟨k+1,mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_self _⟩,g⟩⟩
    intro zm
    obtain ⟨_,g⟩ := mem_iUnion.mp zm
    obtain ⟨k,q⟩ := mem_iUnion.mp g
    exact mem_iUnion.mpr ⟨k.val,q⟩
  change a * volume (⋃ k, S k) ≤ b
  rw [eq,mono.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro n
  let U (k : Fin n) := disjointed S k.val
  have mu (k : Fin n) : MeasurableSet (U k) := MeasurableSet.disjointed ms _
  let E := ⋃ k : Fin n, U k ×ˢ T k.val
  have me : MeasurableSet E := MeasurableSet.iUnion fun k => (mu k).prod (mt k.val)
  have upper : (volume ⊗ₘ ρ) E ≤ b := by
    rw [raw, Measure.map_apply (show Measurable (fun w => (F (π w),w)) from (mf.comp mp).prodMk measurable_id) me]
    refine (measure_mono ?_).trans
      (h n (fun k => F ⁻¹' U k) (fun k => (mu k).preimage mf)
        (fun k l ne => (disjoint_disjointed S (Fin.val_injective.ne ne)).preimage F))
    intro w wm
    obtain ⟨k,s,t⟩ := mem_iUnion.mp wm
    exact mem_iUnion.mpr ⟨k,s,t⟩
  rw [Measure.compProd_apply me] at upper
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' (MeasurableSet.iUnion mu) ?_).trans
    ((setLIntegral_le_lintegral _ _).trans upper)
  intro z zm
  obtain ⟨k,g⟩ := mem_iUnion.mp zm
  have large : a < ρ z (T k.val) := disjointed_subset S k.val g
  exact large.le.trans (measure_mono (fun w wm => mem_iUnion.mpr ⟨k,g,wm⟩))

end
end Aperture101.Motion.Nimbus
