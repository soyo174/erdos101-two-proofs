import ApertureNimbusWeak101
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

def side : Fin 4 → Role := ![.A,.B,.C,.D]

theorem before (p : i < j) : Before (side i) (side j) := by
  fin_cases i <;> fin_cases j <;> first | constructor | exact ((by decide : ¬ _) p).elim

def quartet (g : V → L) (e : Quad V) (i : Fin 4) : L := g (name (side i) e)

def two (i j : Fin 4) (w : Fin 4 → L) : L × L := (w i,w j)

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem continuous_two (i j : Fin 4) : Continuous (two (L:=L) i j) :=
  (continuous_apply i).prodMk (continuous_apply j)

/-- Joint empirical law. All four label projections are kept on one probability space. -/
structure Season (A : Ultra) (ss : ℕ → List V) (tt : ℕ → List (Quad V))
    (f : ℕ → V → L) where
  ν : ProbabilityMeasure L
  γ : ProbabilityMeasure (Fin 4 → L)
  labels : Tendsto (fun n => empirical (ss n) (f n)) (asFilter A) (𝓝 ν)
  rows : Tendsto (fun n => empirical (tt n) (quartet (f n))) (asFilter A) (𝓝 γ)

theorem harvest [CompactSpace L] (A : Ultra) (ss : ℕ → List V)
    (tt : ℕ → List (Quad V)) (f : ℕ → V → L) : Nonempty (Season A ss tt f) := by
  obtain ⟨ν,h⟩ := limit_ultra A (fun n => empirical (ss n) (f n))
  obtain ⟨γ,g⟩ := limit_ultra A (fun n => empirical (tt n) (quartet (f n)))
  exact ⟨⟨ν, γ, h, g⟩⟩

namespace Season

variable (u : Season A ss tt f)

def η (i j : Fin 4) : ProbabilityMeasure (L × L) :=
  u.γ.map (continuous_two i j).measurable.aemeasurable

theorem pairs (i j : Fin 4) (p : A.p (fun n => 0 < (tt n).length)) :
    Tendsto (fun n => empirical (tt n) (two i j ∘ quartet (f n))) (asFilter A)
      (𝓝 (u.η i j)) := by
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ u.rows (continuous_two i j)).congr' ?_
  filter_upwards [(eventual_iff _).mpr p] with n hn
  exact empirical_map hn (quartet (f n)) (continuous_two i j).measurable

theorem dominates (lo : i < j) (dp : 0 < D)
    (good : A.p (fun n => Raw (ss n) (tt n) (X n) (Y n) (W n) R ∧ 0 < (ss n).length ∧
      (ss n).length ^ 2 ≤ D * (tt n).length)) :
    (u.η i j : Measure (L × L)) ≤ (D : ℝ≥0∞) • (u.ν : Measure L).prod (u.ν : Measure L) := by
  have pos : A.p (fun n => 0 < (tt n).length) := by
    apply A.more good
    rintro n ⟨_,s,d⟩
    exact (Nat.pos_of_mul_pos_left ((Nat.pow_pos s).trans_le d))
  have h : Tendsto (fun n => (empirical (ss n) (f n)).prod (empirical (ss n) (f n)))
      (asFilter A) (𝓝 (u.ν.prod u.ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (u.labels.prodMk_nhds u.labels)
  rw [← ProbabilityMeasure.toMeasure_prod]
  refine weak_le dp (u.pairs i j pos) h ?_
  filter_upwards [(eventual_iff _).mpr good, (eventual_iff _).mpr pos] with n hn sn
  exact pair_subsample (before lo) hn.1 hn.2.1 sn hn.2.2 (f n)

end Season

end
end Aperture101.Motion.Nimbus
