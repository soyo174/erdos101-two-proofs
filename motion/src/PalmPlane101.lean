import PalmLocal101
import ApertureGradient101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Aperture101.Sundial
variable {a b c d e f δ ε : K}


structure Plane (A : Ultra) (p : Form K) (x₁ x₂ y₁ y₂ z₁ z₂ : K) (U Ux Y : K → K → K) : Prop where
  turn : ∀ x y, Interior x₁ x₂ x → Interior y₁ y₂ y →
    U x y ≠ 0 ∧ Grad A (fun t => U t y) x (Ux x y) ∧
    Grad A (fun t => Ux x t*(U x t)⁻¹) y 0 ∧ Regular A (fun t => U x t) y
  level : ∀ x z, Interior x₁ x₂ x → Interior z₁ z₂ z →
    Interior y₁ y₂ (Y x z) ∧ p.at3 x (Y x z) z = 0 ∧
    Grad A (fun t => Y t z) x (0 - U x (Y x z))
  single : ∀ x z z', Interior x₁ x₂ x → Interior z₁ z₂ z → Interior z₁ z₂ z' →
    Y x z=Y x z' → z=z'
  unique : ∀ x y z, Interior x₁ x₂ x → Interior y₁ y₂ y → Interior z₁ z₂ z →
    p.at3 x y z = 0 → y=Y x z

end
end Array101.Bend
#print axioms Array101.Bend.Plane
