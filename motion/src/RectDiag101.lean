import RectRough101

/-! Choose one mollifier per sequence index. Almost-everywhere asymptotic
agreement follows from convergence in measure separately in each row. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

def rad (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
theorem rad_null : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def candle (n : ℕ) : Bump :=
  ⟨rad n / 2,rad n,half_pos (rad_pos n),half_lt_self (rad_pos n)⟩

theorem candAe {x : Fn} (ix : Integrable x) :
    ∀ᵐ z ∂volume, Tendsto (fun n => smoothFn (candle n) x z) atTop (𝓝 (x z)) := by
  have b : ∀ᶠ n in atTop, (candle n).rOut ≤ 2*(candle n).rIn :=
    Eventually.of_forall fun n => by change rad n ≤ 2*(rad n/2); linarith
  have e := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := candle) rad_null b ix.locallyIntegrable
  simpa only [smoothFn,checkAt,kernel,convolution_eq_swap,ContinuousLinearMap.lsmul_apply,smul_eq_mul] using e

theorem candFit {R Ω : Set Pt} (cp : IsCompact R) (op : IsOpen Ω) (sub : R ⊆ Ω) :
    ∀ᶠ n in atTop, Fits R Ω (candle n) := by
  obtain ⟨δ,hδ,u⟩ := cp.exists_cthickening_subset_open op sub
  filter_upwards [(tendsto_order.mp rad_null).2 δ hδ] with n hn
  exact (Metric.cthickening_mono hn.le R).trans u

theorem diagonal_ae {μ : Measure Pt} [IsFiniteMeasure μ] {e : ℕ → ℕ → Fn}
    (m : ∀ j n, AEStronglyMeasurable (e j n) μ)
    (h : ∀ j, ∀ᵐ z ∂μ, Tendsto (fun n => e j n z) atTop (𝓝 0))
    {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∃ k : ℕ → ℕ, (∀ j, p (k j)) ∧
      ∀ᵐ z ∂μ, Tendsto (fun j => e j (k j) z) atTop (𝓝 0) := by
  let S (j n : ℕ) := {z | rad j ≤ ‖e j n z‖}
  let d (j : ℕ) := (2:ENNReal)⁻¹ ^ j
  have small (j : ℕ) : ∃ n, p n ∧ μ (S j n) ≤ d j := by
    have u : TendstoInMeasure μ (e j) atTop (0 : Fn) :=
      tendstoInMeasure_of_tendsto_ae (m j) (h j)
    have v : Tendsto (fun n => μ (S j n)) atTop (𝓝 0) := by
      simpa only [S,Pi.zero_apply,sub_zero] using
        (tendstoInMeasure_iff_norm.mp u (rad j) (rad_pos j))
    have a : 0 < d j := ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    exact (hp.and (((tendsto_order.mp v).2 (d j) a).mono fun _ hn => hn.le)).exists
  choose k pk hk using small
  have nul : μ (limsup (fun j => S j (k j)) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hk))
    simpa only [d,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv] using ENNReal.ofNat_ne_top
  refine ⟨k,pk,?_⟩
  rw [ae_iff]
  refine measure_mono_null ?_ nul
  intro z hz
  by_contra bad
  apply hz
  rw [limsup_eq_iInf_iSup_of_nat] at bad
  simp only [Set.iInf_eq_iInter,Set.iSup_eq_iUnion,Set.mem_iInter,Set.mem_iUnion,S,
    Set.mem_ofPred_eq,not_forall,not_exists,not_le] at bad
  obtain ⟨N,hN⟩ := bad
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop N,(tendsto_order.mp rad_null).2 ε hε] with j hj hj'
  rw [dist_zero_right]
  exact (hN j hj).trans hj'

structure Approx {Ω : Set Pt} {W H C : ℝ}
    (Q : Set Pt) (F : ℕ → Rough Ω C) (G : ℕ → Current W H C) : Prop where
  err : ∀ j, (G j).err ≤ (F j).ν.real univ
  div : ∀ j, (G j).div ≤ (F j).μ.real univ
  x : ∀ᵐ z ∂(volume.restrict Q),
    Tendsto (fun j => (G j).X z - (F j).X z) atTop (𝓝 0)
  y : ∀ᵐ z ∂(volume.restrict Q),
    Tendsto (fun j => (G j).Y z - (F j).Y z) atTop (𝓝 0)

theorem approximate {Ω Q : Set Pt} {W H C : ℝ} (F : ℕ → Rough Ω C)
    (cp : IsCompact Q) (op : IsOpen Ω) (sub : rect W H ⊆ Ω) :
    ∃ G : ℕ → Current W H C, Approx Q F G := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using cp.measure_lt_top (μ := volume)⟩
  let dx (j n : ℕ) := smoothFn (candle n) (F j).X - (F j).X
  let dy (j n : ℕ) := smoothFn (candle n) (F j).Y - (F j).Y
  let d (j n : ℕ) (z : Pt) := |dx j n z| + |dy j n z|
  have m (j n : ℕ) : AEStronglyMeasurable (d j n) volume :=
    ((smooth_cont (F j).ix _).aestronglyMeasurable.sub (F j).ix.aestronglyMeasurable).norm.add
      ((smooth_cont (F j).iy _).aestronglyMeasurable.sub (F j).iy.aestronglyMeasurable).norm
  have h (j : ℕ) : ∀ᵐ z ∂volume, Tendsto (fun n => d j n z) atTop (𝓝 0) := by
    filter_upwards [candAe (F j).ix,candAe (F j).iy] with z hx hy
    have ux := (hx.sub_const ((F j).X z)).abs
    have uy := (hy.sub_const ((F j).Y z)).abs
    simpa only [d,dx,dy,Pi.sub_apply,sub_self,abs_zero,add_zero] using ux.add uy
  obtain ⟨k,pk,hk⟩ := diagonal_ae (μ := volume.restrict Q)
    (e := d) (fun j n => (m j n).restrict) (fun j => ae_restrict_of_ae (h j))
    (candFit (isCompact_Icc.prod isCompact_Icc) op sub)
  refine ⟨fun j => (F j).blur (candle (k j)) W H,fun j => (F j).blur_err (pk j),
    fun j => (F j).blur_source (pk j),?_,?_⟩
  · filter_upwards [hk] with z hz
    simp only [Rough.blur_x]
    exact squeeze_zero_norm (fun j => le_add_of_nonneg_right (abs_nonneg _)) hz
  · filter_upwards [hk] with z hz
    simp only [Rough.blur_y]
    exact squeeze_zero_norm (fun j => le_add_of_nonneg_left (abs_nonneg _)) hz

end
end Rect101.Shift
