import ApertureNimbusPatch101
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

abbrev Plane := ℝ × ℝ

def tint (π : Row L → Plane) (G : Plane × L → ℝ) (i j : Fin 4)
    (α θ : ℝ) : Set (Row L) := {w | |G (π w, w i)| < α ∧ θ < |G (π w, w j)|}

def colors (π : Row L → Plane) (U : J → Set Plane) (T : J → Set (Row L)) :
    Set (Row L) := ⋃ k, π ⁻¹' U k ∩ T k

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem tint_open {π : Row L → Plane} (p : Continuous π) {g : Plane × L → ℝ}
    (c : Continuous g) (i j : Fin 4) (α θ : ℝ) :
    IsOpen (tint π g i j α θ) :=
  (isOpen_lt (c.comp (p.prodMk (continuous_apply i))).abs continuous_const).inter
    (isOpen_lt continuous_const (c.comp (p.prodMk (continuous_apply j))).abs)

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem wash [CompactSpace L] {π : Row L → Plane} (p : Continuous π)
    {G : J → Plane × L → ℝ} (c : ∀ k, Continuous (G k)) (ap : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k a b l, a ∈ range π → b ∈ range π →
      dist a b ≤ ε → |G k (a,l) - G k (b,l)| < α := by
  have big := (isCompact_range p).prod (isCompact_univ (X:=L))
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k a b l, a ∈ range π → b ∈ range π →
      dist a b ≤ ε → |G k (a,l) - G k (b,l)| < α := by
    apply eventually_all.mpr
    intro k
    obtain ⟨δ,d,h⟩ := Metric.uniformContinuousOn_iff.mp
      (big.uniformContinuousOn_of_continuous (c k).continuousOn) α ap
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds d)] with ε small
    intro a b l ha hb lo
    rw [← Real.dist_eq]
    apply h _ ⟨ha,mem_univ l⟩ _ ⟨hb,mem_univ l⟩
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact lt_of_le_of_lt lo small
  exact ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and hh).exists

theorem side_covers (k : Role) : ∃ i, side i = k := by
  cases k
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

end
end Aperture101.Motion.Nimbus
