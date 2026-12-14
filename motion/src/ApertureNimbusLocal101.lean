import ApertureNimbusShield101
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
variable {s : List V} {t : List (Quad V)} {R θ ε : ℝ} {D k : ℕ}
  {x y z : V → ℝ} {w S : Quad V → ℝ × ℝ} {i j : Fin 4}

/-- Even a different soft scalar chosen separately near each physical
point cannot witness a fixed asymmetric gap on a dense table. The
allowed tolerance is independent of the localization radius. -/
theorem local_rule (V : Type) (D : ℕ) (rp : 1 ≤ R) (θp : 0 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
      ∀ {s : List V} {t : List (Quad V)} {x y : V → ℝ} {w : Quad V → ℝ × ℝ}
      {i j : Fin 4}, Raw s t x y w R → N ≤ s.length → s.length^2 ≤ D * t.length →
      Reed.bounded t w R →
      (∀ e ∈ t, ∃ z : V → ℝ, ∃ S, Ripple.Soft t x z S ε ∧
        ∀ b ∈ t, dist (w e) (w b) ≤ δ →
          |z (name (side i) b)| < ε ∧ θ < |z (name (side j) b)|) → False := by
  obtain ⟨C,loc⟩ := Reed.basin (V:=V) Entry101.real_supremum R D
  obtain ⟨N,n,ε,ep,kill⟩ := one_panel V rp (Nat.succ_pos C) θp
  refine ⟨ε,ep,?_⟩
  intro δ r
  obtain ⟨M,m,cut⟩ := loc N δ r
  refine ⟨M,m,?_⟩
  intro s t x y w i j g sz cost bound fake
  let zero := fun _ : V => (0 : ℝ)
  let origin := fun _ : Quad V => ((0:ℝ),(0:ℝ))
  have z : Box R 0 := by unfold Box; constructor <;> linarith
  have flat : Reed.compatible t x zero zero w origin := by
    intro e _ a
    simp [zero,origin]
  obtain ⟨u,_,L,h,q,j₁,d,span,_⟩ :=
    cut g sz cost bound (fun _ _ => ⟨z,z⟩) (fun _ _ => z) flat
  have up : 0 < u.length := n.trans_le j₁
  obtain ⟨e,me⟩ := List.exists_mem_of_length_pos
    (Nat.pos_of_mul_pos_left ((Nat.pow_pos up).trans_le d))
  obtain ⟨Z,S,H,bad⟩ := fake e (h.subset me)
  refine kill (z:=Z) (S:=S) (i:=i) (j:=j) q j₁ (d.trans (Nat.mul_le_mul_right _ (Nat.le_succ C)))
    (fun e em => H e (h.subset em)) ?_
  intro b bm
  apply bad b (h.subset bm)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have a := span e me b bm
  exact max_le (abs_le.mpr a.1) (abs_le.mpr a.2)

end
end Aperture101.Motion.Nimbus
