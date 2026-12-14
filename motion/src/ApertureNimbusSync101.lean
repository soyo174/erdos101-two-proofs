import ApertureNimbusBalance101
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
variable {E : Type} [TopologicalSpace E] [SecondCountableTopology E] [Nonempty E]
  {l : L → E → ℝ}
open TopologicalSpace
open ProbabilityTheory
variable {G : E → Plane × L → ℝ} {θ α : ℝ} {a : ℝ≥0∞} {π : Row L → Plane}

/-- Every conditional law of the actual common four-role weak limit
annihilates a scalar test on all roles at once. -/
theorem Panel.synchronized [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    (cl : Continuous (Function.uncurry l))
    (b : ∀ a, Foyer.Faint A ss tt X (fun n i => l (f n i) a))
    (ρ : Kernel (ℝ × ℝ) (Fin 4 → L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (u.γ : Measure (Fin 4 → L)).map
      (fun w => (C.rank (C.point (w 0,w 1)),w))) :
    ∀ᵐ z ∂volume, ∀ (a : E) i j, ∀ᵐ w ∂ρ z,
      l (w i) a = 0 → l (w j) a = 0 := by
  let G (a : E) (v : Plane × L) := l v.2 a
  have c : Continuous (Function.uncurry G) :=
    cl.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  exact p.sync_rule u C cx cy c (fun a => p.affine_form (fun t => l t a) (b a)) ρ raw

end
end Aperture101.Motion.Nimbus
