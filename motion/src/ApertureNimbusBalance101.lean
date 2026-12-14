import ApertureNimbusTinted101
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

/-- The exceptional set in the outer variable is independent of the
coefficient in E, not just a null set for each fixed coefficient. -/
theorem Panel.balance [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) {F : Plane → Plane} (mf : Measurable F)
    (c : Continuous (Function.uncurry G))
    (h : ∀ e, Cohering A tt f X (fun w i => G e (location x y w, w i)))
    {ρ : Kernel Plane (Row L)} [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (u.γ : Measure (Row L)).map (fun w => (F (location x y w),w))) :
    ∀ᵐ z ∂volume, ∀ (e : E) i j, ∀ᵐ w ∂ρ z,
      G e (location x y w,w i) = 0 → G e (location x y w,w j) = 0 := by
  let t := fun n : ℕ => 1 / ((n : ℝ)+1)
  have tp (n : ℕ) : 0 < t n := by unfold t; positivity
  have all : ∀ᵐ z ∂volume, ∀ (n B : ℕ) (i j : Fin 4) (e : E),
      ρ z (sharp (location x y) (G e) i j (t n)) ≤ (B : ℝ≥0∞)⁻¹ :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun B =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
        p.estimate u mf c h raw (tp n) (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top B)) i j
  filter_upwards [all] with z good
  intro e i j
  have no (n : ℕ) : ∀ᵐ w ∂ρ z, ¬ w ∈ sharp (location x y) (G e) i j (t n) := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    exact vanish fun B _ => good n B i j e
  filter_upwards [ae_all_iff.mpr no] with w zero
  intro s
  by_contra ne
  obtain ⟨n,lt⟩ := exists_nat_one_div_lt (abs_pos.mpr ne)
  exact zero n ⟨s,lt⟩

omit [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem same_location (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    {w : Row L} (g : Gaps x w) :
    C.point (w 0,w 1) = location x y w := by
  have h := g 0 1 (by decide)
  rw [Rect101.Shift.Cut.Sight.Cloud.point,Rect101.Shift.Cut.Sight.Cloud.cross,cx,cy]
  unfold location tilt
  rw [max_eq_right (by linarith : 1 ≤ x (w 1) - x (w 0))]
  rfl

theorem Panel.sync_rule [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    (c : Continuous (Function.uncurry G))
    (h : ∀ e, Cohering A tt f X (fun w i => G e (location x y w, w i)))
    (ρ : Kernel Plane (Row L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (u.γ : Measure (Row L)).map (fun w => (C.rank (C.point (w 0,w 1)),w))) :
    ∀ᵐ z ∂volume, ∀ (e : E) i j, ∀ᵐ w ∂ρ z,
      G e (location x y w,w i) = 0 → G e (location x y w,w j) = 0 := by
  apply p.balance u C.mf c h
  rw [raw]
  apply Measure.map_congr
  filter_upwards [p.joint u] with w b
  rw [same_location C cx cy b.1]

end
end Aperture101.Motion.Nimbus
