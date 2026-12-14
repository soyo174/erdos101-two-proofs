import ApertureNimbusHue101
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

/-- Finite local choice, with threshold independent of the number of
indices, the functions tested, and the spatial scale. -/
theorem Panel.tints [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) (bp : 0 < B) (tp : 0 < θ) (i j : Fin 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {J : Type} [Finite J]
      (G : J → Plane × L → ℝ), (∀ k, Continuous (G k)) →
      (∀ k, Cohering A tt f X (fun w i => G k (location x y w, w i))) →
      ∀ U : J → Set Plane, (∀ k, IsOpen (U k)) →
      ∀ r : ℝ, 0 < r →
      (∀ k l a b, a ∈ U k → b ∈ U l → dist a b ≤ r → k = l) →
      (u.γ : Measure (Row L))
        (colors (location x y) U (fun k => tint (location x y) (G k) i j ε θ)) ≤ (B : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨α,ap,rule⟩ := patch_rule V (D*B) p.rp (half_pos tp)
  refine ⟨α/2,half_pos ap,?_⟩
  intro J _ G c h U op r rp split
  let π := location x y
  have pc := location_continuous x y
  obtain ⟨δ,qδ,washδ⟩ := wash pc c (lt_min (half_pos ap) (half_pos tp))
  obtain ⟨N,_,kill⟩ := rule _ (lt_min rp qδ)
  let T := fun k => tint π (G k) i j (α/2) θ
  have oo : IsOpen (colors π U T) :=
    isOpen_iUnion (fun k => ((op k).preimage pc).inter (tint_open pc (c k) i j _ _))
  apply weak_open u.rows oo
  have ready : ∀ᶠ n in asFilter A, ∀ k, ∃ S : Quad V → ℝ × ℝ,
      ∀ e ∈ tt n, ∀ l, |G k (π (quartet (f n) e),quartet (f n) e l) -
        ((S e).1*X n (name (side l) e)+(S e).2)| ≤ α/2 := by
    exact eventually_all.mpr fun k => (eventual_iff _).mpr (h k _ (half_pos ap))
  filter_upwards [ready,(eventual_iff _).mpr p.gauge,(eventual_iff _).mpr p.placed,
    (eventual_iff _).mpr (p.large N),(eventual_iff _).mpr p.dense,
    (eventual_iff _).mpr p.length] with n rdy g place big dense pos
  rw [empirical_apply pos _ oo.measurableSet]
  apply ratio_small bp
  by_contra! many
  let q := quartet (f n)
  let E := (tt n).filter fun e => decide (q e ∈ colors π U T)
  have sub : E.Sublist (tt n) := List.filter_sublist
  have fee : (ss n).length^2 ≤ D*B*E.length := by
    rw [mul_assoc]
    exact dense.trans (Nat.mul_le_mul_left _ many)
  have used (e) (em : e ∈ E) : ∃ k, π (q e) ∈ U k ∧ q e ∈ T k :=
    mem_iUnion.mp (of_decide_eq_true (List.mem_filter.mp em).2)
  have valid (e) (em : e ∈ E) : π (q e) = W n e := (place e (sub.subset em)).2.2
  refine kill (i:=i) (j:=j) (g.raw.restrict sub) big fee (fun e m => ?_) ?_
  · have a := g.bounded e (sub.subset m)
    exact ⟨a.1.widen p.rp, a.2.widen p.rp⟩
  intro e em
  obtain ⟨k,ek,_⟩ := used e em
  obtain ⟨S,s⟩ := rdy k
  refine ⟨fun t => G k (π (q e), f n t), S, ?_⟩
  intro b bm close
  obtain ⟨l,bl,lo,hi⟩ := used b bm
  rw [← valid e em,← valid b bm] at close
  obtain rfl := split k l _ _ ek bl ((le_min_iff.mp close).1)
  have m (o : Fin 4) := washδ k _ _ (q b o) (mem_range_self (q e)) (mem_range_self (q b))
    ((le_min_iff.mp close).2)
  refine ⟨?_,?_,?_⟩
  · intro role
    obtain ⟨o,rfl⟩ := side_covers role
    apply abs_le.mp
    refine (abs_sub_le _ (G k (π (q b),q b o)) _).trans ?_
    exact (add_le_add (lt_min_iff.mp (m o)).1.le (s b (sub.subset bm) o)).trans_eq
      (add_halves α)
  · have a := abs_sub_abs_le_abs_sub (G k (π (q e),q b i)) (G k (π (q b),q b i))
    change |G k (π (q b),q b i)| < α / 2 at lo
    change |G k (π (q e),q b i)| < α
    linarith [a.trans_lt (lt_min_iff.mp (m i)).1]
  have a := abs_sub_abs_le_abs_sub (G k (π (q b),q b j)) (G k (π (q e),q b j))
  rw [abs_sub_comm] at a
  change θ < |G k (π (q b),q b j)| at hi
  change θ / 2 < |G k (π (q e),q b j)|
  linarith [a.trans_lt (lt_min_iff.mp (m j)).2]

end
end Aperture101.Motion.Nimbus
