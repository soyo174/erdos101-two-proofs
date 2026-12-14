import ApertureNimbusFest101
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

theorem diagonal (A : Ultra) (P : ℕ → ℕ → Prop)
    (p : ∀ j, A.p (fun n => P n j)) :
    ∃ j : ℕ → ℕ, Tendsto j (asFilter A) atTop ∧ A.p (fun n => P n (j n)) := by
  classical
  let j (n : ℕ) := Nat.findGreatest (P n) n
  refine ⟨j,tendsto_atTop.mpr fun m => ?_,A.more (p 0) (fun n h => Nat.findGreatest_spec
    (P:=P n) (Nat.zero_le n) h)⟩
  apply (eventual_iff _).mpr
  exact A.more (A.both (p m) (A.tails (P:=fun n=>m≤n) ⟨m,fun _ e=>e⟩))
    fun n h => Nat.le_findGreatest (P:=P n) h.2 h.1

structure Roll (A : Ultra) (ss : ℕ → List V) (tt : ℕ → List (Quad V))
    (f : ℕ → V → L) (X : ℕ → V → ℝ) (W : ℕ → Quad V → Plane) (G : Q → Plane × L → ℝ) where
  B : ℕ
  bp : 0 < B
  k : ℕ → ℕ
  large : Tendsto k (asFilter A) atTop
  ε : ℕ → ℝ
  small : Tendsto ε (asFilter A) (𝓝 0)
  cs : ℕ → List (List (Quad V))
  qs : ℕ → List (Quad V) → Q
  free : A.p (fun n => Cards (ss n) (tt n) (X n) (W n) B (k n) (k n) (ε n) (cs n) ∧
      ∀ c ∈ cs n, ∀ e ∈ c, |G (qs n c) (W n e,f n e.a)| ≤ ε n)

omit [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] [CompactSpace L] [MetricSpace Q] [CompactSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] in
theorem Fest.roll (ev : Fest A ss tt f X W G) : Nonempty (Roll A ss tt f X W G) := by
  classical
  obtain ⟨B,b,all⟩ := ev
  let ε := fun i : ℕ => 1 / ((i:ℝ)+1)
  let P (n j : ℕ) := ∃ cs, Cards (ss n) (tt n) (X n) (W n) B (j+1) (j+1) (ε j) cs ∧
    ∀ c ∈ cs, ∃ q, ∀ e ∈ c, |G q (W n e,f n e.a)| ≤ ε j
  obtain ⟨j,inf,good⟩ := diagonal A P fun i => all (ε i) (by unfold ε; positivity) _ _
    (Nat.succ_pos i) (Nat.succ_pos i)
  let witness (n : ℕ) (H : List (List (Quad V)) × (List (Quad V) → Q)) :=
    Cards (ss n) (tt n) (X n) (W n) B (j n+1) (j n+1) (ε (j n)) H.1 ∧
      ∀ c ∈ H.1, ∀ e ∈ c, |G (H.2 c) (W n e,f n e.a)| ≤ ε (j n)
  have build : ∀ n, P n (j n) → ∃ H, witness n H := by
    rintro n ⟨cs,cards,haveq⟩
    choose! qs use using haveq
    exact ⟨(cs,qs),cards,use⟩
  choose! h use using build
  exact ⟨⟨B,b,fun n => j n+1,tendsto_atTop.mpr fun i =>
    (inf.eventually (eventually_ge_atTop i)).mono fun n e => e.trans (Nat.le_succ _),
    ε ∘ j,tendsto_one_div_add_atTop_nhds_zero_nat.comp inf,fun n => (h n).1,
    fun n => (h n).2,A.more good use⟩⟩

end
end Aperture101.Motion.Nimbus
