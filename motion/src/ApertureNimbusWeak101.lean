import ApertureNimbusSubsample101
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
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  {μs νs : ℕ → ProbabilityMeasure L} {μ ν : ProbabilityMeasure L} {D : ℕ}

/-- Domination on every finite roster passes to the same two weak limits. -/
theorem weak_le (p : 0 < D)
    (h : Tendsto μs (asFilter A) (𝓝 μ)) (k : Tendsto νs (asFilter A) (𝓝 ν))
    (b : ∀ᶠ n in asFilter A, (μs n : Measure L) ≤ (D : ℝ≥0∞) • (νs n : Measure L)) :
    (μ : Measure L) ≤ (D : ℝ≥0∞) • (ν : Measure L) := by
  have dp : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast p.ne'
  have dt := ENNReal.natCast_ne_top D
  refine Measure.le_iff.mpr fun E g => ?_
  rw [g.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun F => iSup_le fun sub => iSup_le fun c => ?_
  rw [Measure.smul_apply, smul_eq_mul, mul_comm]
  by_contra! r
  obtain ⟨a,r₁,r₂⟩ := exists_between r
  have u : (ν : Measure L) E < a / D :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl dp) (Or.inl dt)).mpr r₁
  obtain ⟨U,big,oo,low⟩ := E.exists_isOpen_lt_of_lt _ u
  obtain ⟨G,op,fg,gu⟩ := normal_exists_closure_subset c oo (sub.trans big)
  have large := (r₂.trans_le (measure_mono fg)).trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h op)
  have small := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto k
    (isClosed_closure (s:=G))).trans_lt ((measure_mono gu).trans_lt low)
  obtain ⟨n,d,y,z⟩ := (b.and ((eventually_lt_of_lt_liminf large).and
    (eventually_lt_of_limsup_lt small))).exists
  have v := (Measure.le_iff'.mp d G)
  rw [Measure.smul_apply,smul_eq_mul,mul_comm] at v
  have w := (ENNReal.lt_div_iff_mul_lt (Or.inl dp) (Or.inl dt)).mp
    ((measure_mono subset_closure).trans_lt z)
  exact (not_lt_of_ge v) (w.trans y)

omit [SecondCountableTopology L] in
theorem weak_open {G : Set L} (h : Tendsto μs (asFilter A) (𝓝 μ))
    (g : IsOpen G) {a : ℝ≥0∞} (b : ∀ᶠ n in asFilter A, (μs n : Measure L) G ≤ a) :
    (μ : Measure L) G ≤ a := by
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h g).trans
    (le_trans (liminf_le_limsup) (limsup_le_of_le (h:=b)))

omit [SecondCountableTopology L] in
theorem weak_closed [Nonempty L] {s : ℕ → List V} {f : ℕ → V → L}
    (h : Tendsto (fun n => empirical (s n) (f n)) (asFilter A) (𝓝 μ))
    {E : Set L} (g : IsClosed E)
    (b : ∀ᶠ n in asFilter A, 0 < (s n).length ∧ ∀ i ∈ s n, f n i ∈ E) :
    ∀ᵐ a ∂(μ : Measure L), a ∈ E := by
  rw [ae_iff]
  refine le_antisymm (weak_open h g.isOpen_compl ?_) bot_le
  filter_upwards [b] with n hn
  rw [empirical_apply hn.1 _ g.isOpen_compl.measurableSet]
  have z : count (s n) (fun i => f n i ∈ Eᶜ) = 0 := by
    classical
    simp only [count, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i v
    simp [hn.2 i v]
  rw [z]
  simp

end
end Aperture101.Motion.Nimbus
