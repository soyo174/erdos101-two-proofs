import ApertureNimbusSquares101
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
open ProbabilityTheory
open Burst.Meter (Cards)
variable {Q : Type} {J : Type}
open Metric
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L]

theorem weak_charge {μs : ℕ → ProbabilityMeasure L} {μ : ProbabilityMeasure L}
    (conv : Tendsto μs (asFilter A) (𝓝 μ))
    {b d : ℝ≥0∞} (bf : b ≠ ∞) (df : d ≠ ∞)
    {U F G : Set L} (ou : IsOpen U) (cf : IsClosed F) (cg : IsClosed G)
    (est : ∀ᶠ n in asFilter A, (μs n : Measure L) U ≤ b * (μs n : Measure L) F +
      d * (μs n : Measure L) G) :
    (μ : Measure L) U ≤ b * (μ : Measure L) F + d * (μ : Measure L) G := by
  obtain ⟨u,hu⟩ := limit_ultra A (fun n => (μs n : Measure L) U)
  obtain ⟨f,hf⟩ := limit_ultra A (fun n => (μs n : Measure L) F)
  obtain ⟨g,hg⟩ := limit_ultra A (fun n => (μs n : Measure L) G)
  have a := ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv ou
  have c := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto conv cf
  have e := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto conv cg
  rw [hu.liminf_eq] at a
  rw [hf.limsup_eq] at c
  rw [hg.limsup_eq] at e
  exact a.trans ((le_of_tendsto_of_tendsto hu ((ENNReal.Tendsto.const_mul hf (Or.inr bf)).add
    (ENNReal.Tendsto.const_mul hg (Or.inr df))) est).trans
      (add_le_add (mul_le_mul_right c _) (mul_le_mul_right e _)))

def margin (i : ℕ) := 1 / ((i:ℝ)+1)
theorem margin_pos (i : ℕ) : 0 < margin i := by unfold margin; positivity
theorem margin_anti : Antitone margin := fun _ _ h =>
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

omit [MeasurableSpace L] [BorelSpace L] in
theorem in_all_pads {F : Set L} (cf : IsClosed F) (z : L) :
    (∀i, z ∈ cthickening (margin i) F) ↔ z ∈ F := by
  constructor
  · intro h
    have a : z ∈ closure F := by
      rw [Metric.closure_eq_iInter_cthickening]
      apply Set.mem_iInter₂.mpr
      intro ε ep
      obtain ⟨i,hi⟩ := ((show Tendsto margin atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds ep)).exists
      exact cthickening_mono (le_of_lt hi) _ (h i)
    rwa [cf.closure_eq] at a
  exact fun a i => Metric.closure_subset_cthickening _ _ (subset_closure a)

theorem close_weak {H : Type} [MetricSpace H] (μ : Measure L) [IsFiniteMeasure μ]
    (Z : L → H) (cont : Continuous Z) {F : Set H} (cf : IsClosed F) :
    Tendsto (fun i => μ (Z ⁻¹' cthickening (margin i) F)) atTop (𝓝 (μ (Z ⁻¹' F))) := by
  let S (i) := Z ⁻¹' cthickening (margin i) F
  have c (i) : IsClosed (S i) := Metric.isClosed_cthickening.preimage cont
  have m : Antitone S := fun _ _ e => preimage_mono (cthickening_mono (margin_anti e) _)
  have z : (⋂i, S i) = Z ⁻¹' F := by
    ext x
    simpa only [Set.mem_iInter, S,Set.mem_preimage] using in_all_pads cf (Z x)
  have r := tendsto_measure_iInter_atTop (μ:=μ) (s:=S)
    (fun i => (c i).measurableSet.nullMeasurableSet) m ⟨0,measure_ne_top _ _⟩
  rw [z] at r
  exact r

theorem close_three {H : Type} [MetricSpace H] (μ : Measure L) [IsFiniteMeasure μ]
    (Z : L → H) (cont : Continuous Z) {F : Set H} (cf : IsClosed F)
    {X : Type} [MetricSpace X] (v w : L → X) (cv : Continuous v) (cw : Continuous w)
    {U : Set X} (cu : IsClosed U) :
    Tendsto (fun i => μ {t | Z t ∈ cthickening (margin i) F ∧
      v t ∈ cthickening (margin i) U ∧ w t ∈ cthickening (margin i) U}) atTop
      (𝓝 (μ {t | Z t ∈ F ∧ v t ∈ U ∧ w t ∈ U})) := by
  let S (i) := {t | Z t ∈ cthickening (margin i) F ∧ v t ∈ cthickening (margin i) U ∧
      w t ∈ cthickening (margin i) U}
  have c (i) : IsClosed (S i) := (Metric.isClosed_cthickening.preimage cont).inter
      ((Metric.isClosed_cthickening.preimage cv).inter (Metric.isClosed_cthickening.preimage cw))
  have m : Antitone S := fun _ _ e _ h =>
    ⟨cthickening_mono (margin_anti e) _ h.1,cthickening_mono (margin_anti e) _ h.2.1,
      cthickening_mono (margin_anti e) _ h.2.2⟩
  have z : (⋂i, S i) = {t | Z t ∈ F ∧ v t ∈ U ∧ w t ∈ U} := by
    ext t
    simp only [Set.mem_iInter,S,Set.mem_ofPred_eq,forall_and,in_all_pads cf,in_all_pads cu]
  have r := tendsto_measure_iInter_atTop (μ:=μ) (s:=S)
    (fun i => (c i).measurableSet.nullMeasurableSet) m ⟨0,measure_ne_top _ _⟩
  rw [z] at r
  exact r

end
end Aperture101.Motion.Nimbus
