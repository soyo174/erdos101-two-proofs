import EscapeLens101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i : Fin 4} {x y : C(L,ℝ)} {d : ℕ}

open ProbabilityTheory Mom101.Escape.Jet Rect101
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace L]
    {l : C(L,E →L[ℝ] ℝ)} {P : Rect101.Shift.Pt →L[ℝ] E}


open Burst.Meter (residue Contact Remote)
open Ridge.Compression (Mode)
open Meridian (name)

open Burst.Meter (leadIn spoke faint_feature)
variable {m : ℕ}

theorem Panel.spokes (p : Panel A ss tt f X Y W x y R d D)
    (U V' : C(L,ℝ))
    (wave : ℕ → Mode V ℝ)
    (attrs : A.p (fun n => ∀ i ∈ ss n, U (f n i) = (wave n).u i ∧ V' (f n i) = (wave n).v i))
    (near : Foyer.Flicker A ss tt X W wave)
    (Z : Fin m → C(L,ℝ)) (B : ℕ → V → Fin m → ℝ)
    (be : A.p (fun n => ∀ i ∈ ss n, ∀ j, Z j (f n i) = B n i j))
    (columns : ∀ j, Foyer.Faint A ss tt X (fun n i => B n i j))
    (bridge : ∀ s : Season A ss tt f, ∀ C : Cloud L,
      C.ν = s.ν → C.x = x → C.y = y →
      let γ : Measure (Fin 4 → L) := s.γ
      (∀ᵐ w ∂γ, Pack.orient C w) →
      ∀ K : ℝ, C.K ≤ K →
      (∀ i j : Fin 4, i ≠ j →
        let η := γ.map (two i j)
        η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
        η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume) →
      (∀ᵐ z ∂γ.map (Pack.pos C),
        Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank z)) ∧
      (∀ ρ : Kernel Rect101.Shift.Pt (Fin 4 → L), ∀ [IsFiniteKernel ρ],
        volume ⊗ₘ ρ = γ.map (fun w => (Pack.pos C w,w)) →
        0 < volume {z | ∃ a : ENNReal, 0 < a ∧ ∀ ε : ℝ, 0 < ε →
          ∃ b : Fin (m+2) → ℝ, a ≤ ρ z {w | |ray x Z (w 0) b - (V' (w 0) - C.cross (w 0,w 1) * U (w 0))| ≤ ε}})) :
    ¬ Remote A ss tt X Y wave :=
  p.role (ray_chart x Z) U V' wave attrs near (p.ray_soft Z B be columns) bridge

end
end Aperture101.Motion.Nimbus
