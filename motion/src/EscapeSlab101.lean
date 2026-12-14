import EscapePick101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {κ : Kernel Pt Y} [IsFiniteKernel κ] {l : C(Y,D →L[ℝ] ℝ)}
open TopologicalSpace

def slab (l : C(Y,D →L[ℝ] ℝ)) (d : D) (r : ℝ) :=
  {y | ‖l y d‖ ≤ ‖l y‖ * r}

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
lemma slab_ms (d : D) (r : ℝ) : MeasurableSet (slab l d r) := by
  exact measurableSet_le (by fun_prop) (by fun_prop)

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Y] [BorelSpace Y] in
lemma slab_sub {d e : D} {r s : ℝ} (h : r + dist e d ≤ s) : slab l d r ⊆ slab l e s := by
  intro y hy
  change ‖l y d‖ ≤ ‖l y‖ * r at hy
  rw [dist_eq_norm] at h
  calc
    ‖l y e‖ = ‖l y d + l y (e-d)‖ := by rw [map_sub,add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hy ((l y).le_opNorm _))
    _ ≤ _ := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
lemma slab_lim {m : Measure Y} [IsFiniteMeasure m] {q : ENNReal} {d : D}
    {u : ℕ → D} {r : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 d)) (hr : Tendsto r atTop (𝓝 0))
    (hits : ∀ n, q ≤ m (slab l (u n) (r n))) : q ≤ m {y | l y d = 0} := by
  let v (n : ℕ) := (1/2 : ℝ)^n
  let S (n : ℕ) := slab l d (v n)
  have hv : Tendsto v atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv' (n) : 0 < v n := by unfold v; positivity
  have eq : (⋂ n, S n) = {y | l y d = 0} := by
    ext y
    rw [mem_iInter]
    constructor
    · intro hy
      have a := ge_of_tendsto' (hv.const_mul ‖l y‖) (b := ‖l y d‖) hy
      simpa using a
    · intro e n
      change l y d = 0 at e
      change ‖l y d‖ ≤ ‖l y‖ * v n
      rw [e,norm_zero]
      exact mul_nonneg (norm_nonneg _) (hv' n).le
  have anti : Antitone S := by
    intro i j h
    exact slab_sub (by rw [dist_self,add_zero]; exact
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  rw [←eq]
  refine ge_of_tendsto' (tendsto_measure_iInter_atTop (s := S)
    (fun n => (slab_ms _ _).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩) (fun n => ?_)
  have t : Tendsto (fun i => r i + dist d (u i)) atTop (𝓝 0) := by
    simpa using hr.add (tendsto_const_nhds.dist hu (a := d))
  obtain ⟨i,hi⟩ := (t.eventually (gt_mem_nhds (hv' n))).exists
  exact (hits i).trans (measure_mono (slab_sub hi.le))

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Y] [BorelSpace Y] in
lemma slab_zero (l : C(Y,D →L[ℝ] ℝ)) (d : D) : slab l d 0 = {y | l y d = 0} := by
  ext
  simp [slab]

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
lemma trap_closed {m : Measure Y} [IsFiniteMeasure m] {q : ENNReal} :
    IsClosed {d | q ≤ m {y | l y d = 0}} := by
  rw [isSeqClosed_iff_isClosed.symm]
  intro u d hu hd
  exact slab_lim hd (r := fun _ => 0) tendsto_const_nhds fun n => by
    rw [slab_zero]; exact hu n

end Mom101.Escape.Jet
