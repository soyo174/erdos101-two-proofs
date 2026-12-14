import ApertureNimbusSweep101
import PaletteCards101
import RectSight101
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
open ProbabilityTheory
open Burst.Meter (Cards)
open Rect101.Shift.Cut.Sight (Chart)
variable [CompactSpace L] {Q : Type} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [Nonempty Q] {G : Q → Plane × L → ℝ}

omit [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] [CompactSpace L] [MetricSpace Q] [CompactSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q] in
def Fest (A : Ultra) (ss : ℕ → List V) (tt : ℕ → List (Quad V))
    (f : ℕ → V → L) (X : ℕ → V → ℝ) (W : ℕ → Quad V → Plane) (G : Q → Plane × L → ℝ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ m u : ℕ, 0 < m → 0 < u → A.p (fun n =>
    ∃ cards, Cards (ss n) (tt n) (X n) (W n) B m u ε cards ∧
      ∀ c ∈ cards, ∃ q : Q, ∀ e ∈ c, |G q (W n e,f n e.a)| ≤ ε)

/-- Duty at the interface: one conditional fibre must charge an exact
profile. The parameter q is allowed to depend on the fibre. -/
def Impulse (V : Type) : Prop :=
  ∀ {L : Type} [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
    [Nonempty L] [CompactSpace L] {A : Ultra} {ss : ℕ → List V} {tt : ℕ → List (Quad V)}
    {f : ℕ → V → L} {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {x y : C(L,ℝ)}
    {R : ℝ} {d D : ℕ},
    Panel A ss tt f X Y W x y R d D →
    ∀ (u : Season A ss tt f) (C : Cloud L),
    C.ν = u.ν → C.x = x → C.y = y →
    (∀ᵐ z ∂(u.γ : Measure (Fin 4 → L)).map (fun w => C.rank (C.point (w 0,w 1))),
      Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank z)) →
    ∀ {Q : Type} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q]
    (G : Q → (ℝ × ℝ) × L → ℝ), Continuous (Function.uncurry G) → Fest A ss tt f X W G →
    ∀ (ρ : Kernel (ℝ × ℝ) (Fin 4 → L)) [IsFiniteKernel ρ],
    volume ⊗ₘ ρ = (u.γ : Measure (Fin 4 → L)).map
      (fun w => (C.rank (C.point (w 0,w 1)),w)) →
    0 < volume {z | ∃ q : Q, 0 < ρ z {w | G q (C.point (w 0,w 1),w 0) = 0}}

end
end Aperture101.Motion.Nimbus
