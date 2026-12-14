import RectTilt101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

def pace (B : Pt →L[ℝ] Pt) (i : A × A) (u : ℝ) :=
  Dist.dist (B (D.sweep.path (i.1,D.quant i+u))) (B (D.rank (D.point i)))

def calm (B : Pt →L[ℝ] Pt) (n : ℕ) : Set (A × A) :=
  {i | ∀ u : ℝ, 0 < u → u < 1/(n+1:ℝ) → D.pace B i u ≤ ((D.K:ℝ)+1)*u}

theorem calm_meas (B : Pt →L[ℝ] Pt) (n : ℕ) : MeasurableSet (D.calm B n) := by
  let W (u : ℝ) := {i | u ≤ 0 ∨ 1/(n+1:ℝ) ≤ u ∨ D.pace B i u ≤ ((D.K:ℝ)+1)*u}
  have e : D.calm B n = ⋂ q : ℚ, W q := by
    ext i
    constructor
    · intro h
      refine mem_iInter.mpr fun q => ?_
      exact or_iff_not_imp_left.mpr fun a => or_iff_not_imp_left.mpr fun b =>
        h _ (not_le.mp a) (not_le.mp b)
    · intro h u hu hr
      have c : Continuous (D.pace B i) :=
        (B.continuous.comp ((D.sweep.lip i.1).continuous.comp
          (continuous_const.add continuous_id))).dist continuous_const
      have d : IsClosed {v | i ∈ W v} :=
        isClosed_Iic.union (isClosed_Ici.union (isClosed_le c (continuous_const.mul continuous_id)))
      have mem : i ∈ W u := (closure_minimal (s := range ((↑) : ℚ → ℝ))
        (by rintro _ ⟨q,rfl⟩; exact mem_iInter.mp h q) d) (Rat.denseRange_cast u)
      exact (mem.resolve_left hu.not_ge).resolve_left hr.not_ge
  rw [e]
  apply MeasurableSet.iInter
  intro q
  have m : Measurable (fun i => D.pace B i q) :=
    (B.continuous.measurable.comp (D.sweep.meas.comp
      (measurable_fst.prodMk (D.mq.add measurable_const)))).dist
      (B.continuous.measurable.comp (D.mf.comp D.mp))
  exact (MeasurableSet.const _).union
    ((MeasurableSet.const _).union (measurableSet_le m measurable_const))

theorem calm_mono (B : Pt →L[ℝ] Pt) : Monotone (D.calm B) := by
  intro n m h i hi u p l
  exact hi u p (l.trans_le (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)))

theorem calm_deriv (B : Pt →L[ℝ] Pt) {i : A × A} {v : Pt}
    (d : HasDerivAt (fun t => D.sweep.path (i.1,t)) v (D.quant i)) (b : ‖B v‖ ≤ D.K) :
    ∃ n : ℕ, i ∈ D.calm B n := by
  have hd := B.hasFDerivAt.comp_hasDerivAt _ d
  have l := (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).norm
  have e := (tendsto_order.mp l).2 ((D.K:ℝ)+1) (by linarith)
  obtain ⟨s,sp,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  have te : Tendsto (fun n : ℕ=> 1/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := ((tendsto_order.mp te).2 _ sp).exists
  refine ⟨n,?_⟩
  intro u hp hl
  have hu := hs (show u ∈ Ioo 0 s from ⟨hp,hl.trans hn⟩)
  simp only [mem_ofPred_eq,Function.comp_apply,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos hp,inv_mul_lt_iff₀ hp] at hu
  rw [pace,D.rank_params,dist_eq_norm,mul_comm]
  exact hu.le

def mask (B : Pt →L[ℝ] Pt) (n : ℕ) := D.calm B n ∩ Prod.swap ⁻¹' D.calm B n
theorem mask_ms (B : Pt →L[ℝ] Pt) (n : ℕ) : MeasurableSet (D.mask B n) :=
  (D.calm_meas B n).inter (measurable_swap (D.calm_meas B n))

variable {B : Pt →L[ℝ] Pt} {z : Pt} {r : ℝ} {S T : Set A} {n : ℕ}
def waits (B : Pt →L[ℝ] Pt) (z : Pt) (r : ℝ) (S : Set A) :=
    {a | ENNReal.ofReal r ≤ clock2 (Prod.mk a ⁻¹' (D.ticker ⁻¹'
      (box B z (((D.K:ℝ)+2)*r) ×ˢ S)))}

theorem wait_fee (hs : MeasurableSet S) :
    ENNReal.ofReal r * D.ν (D.waits B z r S) ≤
    D.passage (box B z (((D.K:ℝ)+2)*r) ×ˢ S) := by
  have m : MeasurableSet (box B z (((D.K:ℝ)+2)*r)) :=
    B.continuous.measurable measurableSet_closedBall
  have h := m.prod hs
  rw [← setLIntegral_const,passage,Measure.map_apply D.tick h,Measure.prod_apply (D.tick h)]
  exact (setLIntegral_mono (measurable_measure_prodMk_left (D.tick h))
    (fun _ ha => ha)).trans (lintegral_mono_set (subset_univ _ ) |>.trans
      (by rw [Measure.restrict_univ]))

theorem waiting (rl : r < 1/(n+1:ℝ)) {i : A × A} (ca : i ∈ D.calm B n) (ha : i.1 ∈ S)
    (hc : D.rank (D.point i) ∈ box B z r) : i.1 ∈ D.waits B z r S := by
  have rl' : r ≤ 1 := rl.le.trans (div_le_self zero_le_one (by simp))
  let t := D.quant i
  have tp : 0 ≤ t := measureReal_nonneg
  have tl : t ≤ 1 := measureReal_le_one
  have e : ENNReal.ofReal r = volume (Ioc t (t+r)) := by rw [Real.volume_Ioc,add_sub_cancel_left]
  unfold waits
  simp only [mem_ofPred_eq]
  rw [clock2,Measure.restrict_apply' measurableSet_Ioc,e]
  apply measure_mono
  intro y hy
  refine ⟨⟨?_,ha⟩,tp.trans_lt hy.1,hy.2.trans (by linarith)⟩
  change Dist.dist (B (D.sweep.path (i.1,y))) (B z) ≤ _
  have yr : y-t ≤ r := by linarith [hy.2]
  have v := ca (y-t) (sub_pos.mpr hy.1) (yr.trans_lt rl)
  unfold pace at v
  rw [show D.quant i + (y-t) = y from add_sub_cancel _ _] at v
  rw [show ((D.K:ℝ)+2)*r = ((D.K:ℝ)+1)*r + r by ring]
  exact (dist_triangle _ _ _).trans (add_le_add
    (v.trans (mul_le_mul_of_nonneg_left yr (by positivity))) hc)

theorem capture_box (rl : r < 1/(n+1:ℝ)) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    (ENNReal.ofReal r)^2 * D.ν.prod D.ν
      ((D.rank ∘ D.point) ⁻¹' box B z r ∩ ((S ×ˢ T) ∩ D.mask B n)) ≤
    D.passage (box B z (((D.K:ℝ)+2)*r) ×ˢ S) *
    D.passage (box B z (((D.K:ℝ)+2)*r) ×ˢ T) := by
  have h : D.ν.prod D.ν ((D.rank ∘ D.point) ⁻¹' box B z r ∩ ((S ×ˢ T) ∩ D.mask B n)) ≤
      D.ν.prod D.ν (D.waits B z r S ×ˢ D.waits B z r T) := by
    apply measure_mono_ae
    filter_upwards [D.pair_off] with i hi
    rintro ⟨hc,⟨u,v⟩,a,b⟩
    refine ⟨D.waiting rl a u hc,D.waiting rl (i := i.swap) b v ?_⟩
    rw [D.swap_point i hi]
    exact hc
  rw [Measure.prod_prod] at h
  refine (mul_le_mul_right h _).trans ?_
  rw [pow_two,mul_mul_mul_comm]
  exact mul_le_mul' (D.wait_fee hs) (D.wait_fee ht)

end
end Rect101.Shift.Cut.Sight.Cloud
