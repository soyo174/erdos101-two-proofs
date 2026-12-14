import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import MomentRecover101
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Topology
noncomputable section
namespace Mom101

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z}

/-- A single subsequence for countably many real L² limits. -/
theorem countable {F : ℕ → ℕ → Z → ℝ} {f : ℕ → Z → ℝ}
    (h : ∀ i, Tendsto (fun j => ∫ z, (F i j z - f i z)^2 ∂m) atTop (𝓝 0))
    (hi : ∀ i j, Integrable (fun z => (F i j z - f i z)^2) m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂m, ∀ i,
      Tendsto (fun k => F i (s k) z) atTop (𝓝 (f i z)) := by
  let S (n j : ℕ) (z : Z) := ∑ i ∈ Finset.range n, (F i j z - f i z)^2
  have a (n j) : Integrable (S n j) m :=
    integrable_finsetSum _ (fun i _ => hi i j)
  have b (n j z) : 0 ≤ S n j z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e (n : ℕ) : ∀ᶠ j in atTop, (∫ z, S n j z ∂m) < 1 / ((n : ℝ)+1) := by
    have r : Tendsto (fun j => ∫ z, S n j z ∂m) atTop (𝓝 0) := by
      have l := tendsto_finsetSum (f := fun i j => ∫ z, (F i j z - f i z)^2 ∂m)
        (a := fun _ => 0) (Finset.range n) (fun i _ => h i)
      simpa only [S, integral_finsetSum _ (fun i _ => hi i _), Finset.sum_const_zero] using l
    exact (tendsto_order.mp r).2 _ (by positivity)
  obtain ⟨s,hs,small⟩ := extraction_forall_of_eventually e
  let T (n : ℕ) := S n (s n)
  have l : Tendsto (fun n => ∫ z, T n z ∂m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => integral_nonneg (b n (s n))) (fun n => (small n).le)
  have l' : TendstoInMeasure m T atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (a n _).1) aestronglyMeasurable_zero ?_
    simpa only [sub_zero, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (show Integrable (T _) m from a _ _),
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ T _ _ from b _ _ _),
      ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal l
  obtain ⟨v,hv,t⟩ := l'.exists_seq_tendsto_ae
  refine ⟨s ∘ v, hs.comp hv, ?_⟩
  filter_upwards [t] with z hz
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have w : ∀ᶠ k in atTop, T (v k) z < ε^2 := (tendsto_order.mp hz).2 _ (pow_pos hε _)
  filter_upwards [w, hv.tendsto_atTop.eventually (eventually_gt_atTop i)] with k hk ik
  rw [Real.dist_eq, ← abs_of_pos hε, ← sq_lt_sq]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (F j (s (v k)) z - f j z)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr ik)) hk


namespace Law
open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X]

theorem pick_err (L : Law m X) (z : Z) (f g : Test X) :
    |L.pick f z - L.pick g z| ≤ ‖f-g‖ * L.pick 1 z := by
  unfold pick
  rw [← integral_sub (cint _ _) (cint _ _), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((cint (L.atZ z) f).sub' (cint _ g)).abs ((cint _ (1 : Test X)).const_mul ‖f-g‖) ?_)
  refine Eventually.of_forall fun a => ?_
  simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs, ContinuousMap.one_apply, mul_one]
    using (f - g).norm_coe_le_norm a

theorem dense_extension {F : ℕ → Law m X} {L : Law m X} {B : ℝ}
    {z : Z} (b : ∀ j, ‖(F j).pick 1 z‖ ≤ B) (d : ‖L.pick 1 z‖ ≤ B)
    {t : ℕ → Test X} (ht : DenseRange t)
    (a : ∀ k, Tendsto (fun j => (F j).pick (t k) z) atTop (𝓝 (L.pick (t k) z))) (f : Test X) :
    Tendsto (fun j => (F j).pick f z) atTop (𝓝 (L.pick f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hB : 0 < B + 1 := by linarith [norm_nonneg (L.pick 1 z)]
  have p : 0 < ε / 3 := by linarith
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp ht f _ (div_pos p hB)
  rw [dist_eq_norm, lt_div_iff₀ hB] at hk
  have w (Y : Law m X) (hy : ‖Y.pick 1 z‖ ≤ B) :
      |Y.pick f z - Y.pick (t k) z| < ε/3 := by
    rw [Real.norm_eq_abs] at hy
    have h : Y.pick 1 z ≤ B + 1 := by linarith [le_abs_self (Y.pick 1 z)]
    exact (Y.pick_err z f (t k)).trans_lt
      ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_lt hk)
  filter_upwards [Metric.tendsto_nhds.mp (a k) _ p] with j hj
  rw [Real.dist_eq] at hj ⊢
  have h1 := w (F j) (b j)
  have h2 := w L d
  rw [abs_sub_comm] at h2
  have h3 := abs_sub_le ((F j).pick (t k) z) (L.pick (t k) z) (L.pick f z)
  exact (abs_sub_le _ ((F j).pick (t k) z) _).trans_lt (by linarith only [h1,h2,h3,hj])

/-- A common subsequence with weak convergence of every conditional
label-angle law, on a single full-measure set. -/
theorem ae_weak [IsFiniteMeasure m] [SecondCountableTopology X] [LocallyCompactSpace X]
    {F : ℕ → Law m X} {L : Law m X}
    (bounds : ∀ f, ∃ B : ℝ, (∀ j, Bdd m B ((F j).pick f)) ∧ Bdd m B (L.pick f))
    (strong : ∀ f, Tendsto (fun j => ∫ z, ((F j).pick f z - L.pick f z)^2 ∂m) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂m, ∀ f : Test X,
      Tendsto (fun j => (F (s j)).pick f z) atTop (𝓝 (L.pick f z)) := by
  let t := denseSeq (Test X)
  have hi (i j : ℕ) : Integrable (fun z => ((F j).pick (t i) z - L.pick (t i) z)^2) m := by
    obtain ⟨B,b,d⟩ := bounds (t i)
    have q : Bdd m (B+B) (fun z => (F j).pick (t i) z - L.pick (t i) z) := by
      refine ⟨(b j).meas.sub d.meas,?_⟩
      filter_upwards [(b j).bd,d.bd] with z ha hb
      exact (norm_sub_le _ _).trans (add_le_add ha hb)
    simpa only [sq] using q.pair q.integrable
  obtain ⟨s,hs,ha⟩ := countable (F := fun i j => (F j).pick (t i))
    (f := fun i => L.pick (t i)) (fun i => strong _) hi
  obtain ⟨B,b,d⟩ := bounds 1
  refine ⟨s,hs,?_⟩
  filter_upwards [ha,ae_all_iff.mpr (fun j => (b j).bd),d.bd] with z hz hb hd
  exact dense_extension (F := fun j => F (s j)) (fun j => hb (s j)) hd
    (denseRange_denseSeq _) hz

end Law
end Mom101
