import EscapeClear101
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

open Burst.Meter (facade trio Checkpoint leadIn_eta facade_dot leadIn_dot)

theorem Panel.static (p : Panel A ss tt f X Y W x y R d D) (s : Season A ss tt f)
    (Z : Fin m → C(L,ℝ)) (B : ℕ → V → Fin m → ℝ)
    (be : A.p (fun n => ∀ i ∈ ss n, ∀ j, Z j (f n i) = B n i j))
    (columns : ∀ j, Foyer.Faint A ss tt X (fun n i => B n i j))
    (clean : Clean A ss (fun n => facade (X n) (Y n) (B n)))
    (C : Cloud L) (cn : C.ν = s.ν) (cx : C.x = x) (cy : C.y = y)
    (line : ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)), Pack.orient C w)
    (K : ℝ) (hk : C.K ≤ K)
    (hp : ∀ i j : Fin 4, i ≠ j →
      let η := (s.γ : Measure (Fin 4 → L)).map (two i j)
      η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
      η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume)
    (ρ : Kernel Rect101.Shift.Pt (Fin 4 → L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (s.γ : Measure (Fin 4 → L)).map (fun w => (Pack.pos C w,w))) :
    ∀ᵐ z ∂volume, ∀ (a : Fin (m+2) → ℝ), a ≠ 0 → ∀ i, ρ z {w | ray x Z (w i) a = 0} = 0 := by
  have h : Mom101.Escape.Jet.Chart C.x (ray x Z) (pencil m) := by
    rw [cx]
    exact ray_chart x Z
  have cl : Continuous (Function.uncurry (fun w a => ray x Z w a)) :=
    ((ray x Z).continuous.comp continuous_fst).clm_apply continuous_snd
  have soft := p.ray_soft Z B be columns
  refine h.four_null _ line K hk hp (suitable line K hk hp) ?_ ρ raw
    (p.synchronized s C cx cy cl soft ρ raw) ?_
  · rw [cx]
    exact p.affine_all s cl soft
  · rw [cn,cy]
    exact p.ray_clear s Z B be columns clean

theorem Panel.static_checkpoint (p : Panel A ss tt f X Y W x y R d D) (s : Season A ss tt f)
    (Z : Fin m → C(L,ℝ)) (B : ℕ → V → Fin m → ℝ)
    (be : A.p (fun n => ∀ i ∈ ss n, ∀ j, Z j (f n i) = B n i j))
    (columns : ∀ j, Foyer.Faint A ss tt X (fun n i => B n i j))
    {η : ℝ} (ep : 0 < η)
    (check : A.p (fun n => Checkpoint (ss n) (facade (X n) (Y n) (B n)) η))
    (C : Cloud L) (cn : C.ν = s.ν) (cx : C.x = x) (cy : C.y = y)
    (line : ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)), Pack.orient C w)
    (K : ℝ) (hk : C.K ≤ K)
    (hp : ∀ i j : Fin 4, i ≠ j →
      let η := (s.γ : Measure (Fin 4 → L)).map (two i j)
      η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
      η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume)
    (ρ : Kernel Rect101.Shift.Pt (Fin 4 → L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (s.γ : Measure (Fin 4 → L)).map (fun w => (Pack.pos C w,w))) :
    ∀ᵐ z ∂volume, ∀ (a : Fin (m+2) → ℝ), a ≠ 0 → ∀ i, ρ z {w | ray x Z (w i) a = 0} = 0 := by
  exact p.static s Z B be columns (Foyer.independent ep check) C cn cx cy line K hk hp ρ raw

end
end Aperture101.Motion.Nimbus
