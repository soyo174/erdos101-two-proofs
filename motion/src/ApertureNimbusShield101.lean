import ApertureNimbusAffine101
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

theorem slot_unique (g : Raw s t x y w R) {i j : Fin 4} (ne : i ≠ j)
    (e : Quad V) (p : e ∈ t) (f : Quad V) (q : f ∈ t)
    (a : name (side i) e = name (side i) f) (b : name (side j) e = name (side j) f) :
    e = f := by
  rcases lt_or_gt_of_ne ne with lo|lo
  · apply g.gr.uq _ p _ q _ ((before lo).edge _)
    rw [a,b]
    exact (before lo).edge _
  apply g.gr.uq _ p _ q _ ((before lo).edge _)
  rw [b,a]
  exact (before lo).edge _

theorem slot_size (g : Raw s t x y w R) {P : V → Prop}
    (h : ∀ e ∈ t, P (name (side i) e)) : t.length ≤ count s P * s.length := by
  classical
  let j : Fin 4 := if i = 0 then 1 else 0
  have ne : i ≠ j := by unfold j; split <;> omega
  let a := fun e : Quad V => (name (side i) e,name (side j) e)
  let l := s.filter fun u => decide (P u)
  have inj : (t.map a).Nodup := g.gr.nd.map_on fun e p f q eq =>
    slot_unique g ne _ p _ q (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have sub : t.map a ⊆ l ×ˢ s := by
    intro u v
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp v
    exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨in_sheet g em _,decide_eq_true (h e em)⟩,
      in_sheet g em _⟩
  have b := (inj.subperm sub).length_le
  rw [List.length_map,List.length_product] at b
  exact b

theorem one_panel (V : Type) (rp : 1 ≤ R) (dp : 0 < D) (θp : 0 < θ) :
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {s : List V} {t : List (Quad V)} {x y z : V → ℝ} {w S : Quad V → ℝ × ℝ}
      {i j : Fin 4}, Raw s t x y w R → N ≤ s.length → s.length^2 ≤ D * t.length →
      Ripple.Soft t x z S ε →
      (∀ e ∈ t, |z (name (side i) e)| < ε ∧ θ < |z (name (side j) e)|) → False := by
  obtain ⟨law,cg,bar,cp⟩ := Entry101.real_interfaces V
  obtain ⟨N,n,δ,r,a⟩ := shield law cg bar cp R D (2*D) rp dp (by omega)
  refine ⟨2*D*N,by positivity,θ*δ,mul_pos θp r,?_⟩
  intro s t x y z w S i j g size cost soft low
  have sp : 0 < s.length := (show 0 < 2*D*N by positivity).trans_le size
  obtain ⟨u,_,F,h,q,l,m,v⟩ := Wave.strong g sp cost
  have up : N ≤ u.length :=
    Nat.le_of_mul_le_mul_left (size.trans l) (by positivity)
  have fp : 0 < F.length := Nat.pos_of_mul_pos_left ((Nat.pow_pos (n.trans_le up)).trans_le m)
  obtain ⟨e,em⟩ := List.exists_mem_of_length_pos fp
  have far : ¬∀ i ∈ u, Box θ (z i) := fun small =>
    (not_le_of_gt (low e (h.subset em)).2) (abs_le.mpr (small _ (in_sheet q em _)))
  have tiny := a θ θp up q v (S:=S) (fun f fm => soft f (h.subset fm)) far
  have supply := slot_size q (i:=i) (P:=fun i => Box (θ*δ) (z i)) fun f fm =>
    abs_le.mp (low f (h.subset fm)).1.le
  have endgame := (Nat.mul_le_mul_left (2*D) supply).trans_lt
    (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right tiny (n.trans_le up) :
      2*D*(count u (fun i => Box (θ*δ) (z i))*u.length) < u.length*u.length)
  rw [sq] at m
  exact (not_lt_of_ge m) endgame

end
end Aperture101.Motion.Nimbus
