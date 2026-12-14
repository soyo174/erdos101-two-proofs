import ApertureNimbusSeasons101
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

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] in
theorem separator [CompactSpace L] (lo : i < j) (x : C(L,ℝ))
    (good : A.p (fun n => Raw (ss n) (tt n) (X n) (Y n) (W n) R ∧ 0 < (tt n).length ∧
      ∀ a ∈ ss n, x (f n a) = X n a)) :
    ∃ m : ℝ, A.p (fun n => ∀ e ∈ tt n,
      x (quartet (f n) e i) ≤ m - 1/4 ∧ m + 1/4 ≤ x (quartet (f n) e j)) := by
  classical
  have peaks (n : ℕ) : ∃ a : L, 0 < (tt n).length →
      (∃ e ∈ tt n, quartet (f n) e i = a) ∧ ∀ e ∈ tt n, x (quartet (f n) e i) ≤ x a := by
    by_cases p : 0 < (tt n).length
    · obtain ⟨e,h,z⟩ := (tt n).toFinset.exists_max_image (fun e => x (quartet (f n) e i))
        ((List.toFinset_nonempty_iff _).mpr (List.ne_nil_of_length_pos p))
      exact ⟨_, fun _ => ⟨⟨e,List.mem_toFinset.mp h,rfl⟩,
        fun u v => z u (List.mem_toFinset.mpr v)⟩⟩
    exact ⟨Classical.arbitrary _, fun r => (p r).elim⟩
  choose a h using peaks
  obtain ⟨b,w⟩ := limit_ultra A a
  have z : Tendsto (fun n => x (a n)) (asFilter A) (𝓝 (x b)) := (x.continuous.tendsto b).comp w
  refine ⟨x b + 1/2, (eventual_iff _).mp ?_⟩
  filter_upwards [(eventual_iff _).mpr good, Metric.tendsto_nhds.mp z (1/4) (by norm_num)]
    with n hn eps
  rw [Real.dist_eq, abs_lt] at eps
  obtain ⟨q,p,g⟩ := hn
  obtain ⟨⟨e,d,eq⟩,top⟩ := h n p
  intro v u
  refine ⟨by linarith [top v u],?_⟩
  have gap : x (a n) + 1 ≤ x (quartet (f n) v j) := by
    rw [← eq, quartet, quartet, g _ (in_sheet q d _), g _ (in_sheet q u _)]
    exact (before lo).sep q d u
  linarith

namespace Season

theorem split [CompactSpace L] (u : Season A ss tt f) (lo : i < j) (x : C(L,ℝ))
    (good : A.p (fun n => Raw (ss n) (tt n) (X n) (Y n) (W n) R ∧ 0 < (tt n).length ∧
      ∀ a ∈ ss n, x (f n a) = X n a)) :
    ∃ m : ℝ, ∀ᵐ p ∂(u.η i j : Measure (L × L)), x p.1 ≤ m - 1/4 ∧ m + 1/4 ≤ x p.2 := by
  obtain ⟨m,h⟩ := separator lo x good
  have pos := A.more good (fun n v => v.2.1)
  refine ⟨m,weak_closed (u.pairs i j pos)
    (E := {p | x p.1 ≤ m - 1/4} ∩ {p | m + 1/4 ≤ x p.2}) ?_ ?_⟩
  · exact (isClosed_le (x.continuous.comp continuous_fst) continuous_const).inter
      (isClosed_le continuous_const (x.continuous.comp continuous_snd))
  exact (eventual_iff _).mpr (A.both pos h)

end Season

end
end Aperture101.Motion.Nimbus
