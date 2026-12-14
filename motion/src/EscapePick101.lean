import EscapeCloud101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet

open TopologicalSpace
variable {X E : Type} [MeasurableSpace X] [MetricSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E] [SecondCountableTopology E]

/-- Elementary closed-valued selector. Compact hit tests suffice. -/
theorem compact_pick (C : X → Set E)
    (closed : ∀ z, IsClosed (C z)) (pos : ∀ z, (C z).Nonempty)
    (hit : ∀ B : Set E, IsCompact B → MeasurableSet {z | ∃ d ∈ B, d ∈ C z}) :
    ∃ g : X → E, Measurable g ∧ ∀ z, g z ∈ C z := by
  classical
  let r (n : ℕ) := (1/2 : ℝ)^n
  have rp (n) : 0 < r n := by unfold r; positivity
  let c := denseSeq E
  let H (n : ℕ) (i : ℕ) (z : X) := ∃ d ∈ closedBall (c i) (r n), d ∈ C z
  have mh (n i : ℕ) := hit _ (isCompact_closedBall (c i) (r n))
  let S (n : ℕ) := {u : X → E // Measurable u ∧ ∀ z, ∃ d ∈ closedBall (u z) (r n), d ∈ C z}
  have start : Nonempty (S 0) := by
    have h : ∀ z, ∃ i, H 0 i z := by
      intro z
      obtain ⟨d,hd⟩ := pos z
      obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt d (rp 0)
      exact ⟨i,d,hi.le,hd⟩
    exact ⟨fun z => c (Nat.find (h z)), (measurable_of_countable c).comp
      (measurable_find h (mh 0)), fun z => Nat.find_spec (h z)⟩
  have step (n : ℕ) (u : S n) :
      ∃ v : S (n+1), ∀ z, dist (u.val z) (v.val z) ≤ 2 * r n := by
    let P (z : X) (i : ℕ) := H (n+1) i z ∧ dist (u.val z) (c i) ≤ 2 * r n
    have h : ∀ z, ∃ i, P z i := by
      intro z
      obtain ⟨d,hd,he⟩ := u.property.2 z
      obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt d (rp (n+1))
      refine ⟨i,⟨d,hi.le,he⟩,?_⟩
      rw [mem_closedBall,dist_comm] at hd
      have e : r (n+1) = r n*(1/2) := pow_succ _ _
      exact (dist_triangle _ d _).trans (by change dist _ d + dist d (denseSeq E i) ≤ _; linarith [rp n])
    have m : Measurable (fun z => Nat.find (h z)) :=
      measurable_find h fun i => (mh (n+1) i).inter
        (measurableSet_le (u.property.1.dist measurable_const) measurable_const)
    exact ⟨⟨fun z => c (Nat.find (h z)),(measurable_of_countable c).comp m,
      fun z => (Nat.find_spec (h z)).1⟩,fun z => (Nat.find_spec (h z)).2⟩
  choose nxt hn using step
  let v : ∀ n, S n := Nat.rec start.some nxt
  have conv (z : X) := cauchySeq_tendsto_of_complete (u := fun n => (v n).val z)
    (cauchySeq_of_le_geometric (1/2) 2 (by norm_num) fun n => hn n (v n) z)
  choose g hg using conv
  refine ⟨g,measurable_of_tendsto_metrizable (fun n => (v n).property.1)
    (tendsto_pi_nhds.mpr hg),fun z => ?_⟩
  choose d hd he using fun n => (v n).property.2 z
  refine (closed z).mem_of_tendsto (f := d) (b := atTop) ?_ (Eventually.of_forall he)
  apply tendsto_of_tendsto_of_dist (hg z)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm]; exact mem_closedBall.mp (hd n))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Mom101.Escape.Jet
