import RectArea101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

/-- Extra time at the right endpoint is harmless: we only use this law for
an upper bound, including in the presence of a singular first marginal. -/
def clock2 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 2)
instance : IsFiniteMeasure clock2 := by unfold clock2; infer_instance

def ticker (i : A × ℝ) := (D.sweep.path i,i.1)
theorem tick : Measurable D.ticker := D.sweep.meas.prodMk measurable_fst
def passage : Measure (Pt × A) := (D.ν.prod clock2).map D.ticker
instance : IsFiniteMeasure D.passage := by unfold passage; infer_instance

def stayed (z : Pt) (r : ℝ) (S : Set A) :=
    {a | ENNReal.ofReal r ≤ clock2 (Prod.mk a ⁻¹' (D.ticker ⁻¹'
      (Metric.closedBall z (((D.K:ℝ)+1)*r) ×ˢ S)))}

variable {z : Pt} {r : ℝ} {S T : Set A}
theorem stayed_ms (hs : MeasurableSet S) : MeasurableSet (D.stayed z r S) :=
  measurableSet_le measurable_const (measurable_measure_prodMk_left
    (D.tick (measurableSet_closedBall.prod hs)))

theorem ticket (hs : MeasurableSet S) :
    ENNReal.ofReal r * D.ν (D.stayed z r S) ≤
    D.passage (Metric.closedBall z (((D.K:ℝ)+1)*r) ×ˢ S) := by
  have h := (measurableSet_closedBall (x := z) (ε := ((D.K:ℝ)+1)*r)).prod hs
  rw [← setLIntegral_const,passage,Measure.map_apply D.tick h,Measure.prod_apply (D.tick h)]
  exact (setLIntegral_mono (measurable_measure_prodMk_left (D.tick h))
    (fun _ ha => ha)).trans (lintegral_mono_set (subset_univ _ ) |>.trans
      (by rw [Measure.restrict_univ]))

theorem linger (rl : r≤1) (a b : A)
    (ha : a ∈ S) (hc : D.rank (D.point (a,b)) ∈ Metric.closedBall z r) :
    a ∈ D.stayed z r S := by
  let t := D.quant (a,b)
  have tp : 0 ≤ t := measureReal_nonneg
  have tl : t ≤ 1 := measureReal_le_one
  rw [D.rank_params] at hc
  change Dist.dist (D.sweep.path (a,t)) z ≤ r at hc
  have e : ENNReal.ofReal r = volume (Ioc t (t+r)) := by
    rw [Real.volume_Ioc,add_sub_cancel_left]
  unfold stayed
  simp only [mem_ofPred_eq]
  rw [clock2,Measure.restrict_apply' measurableSet_Ioc,e]
  apply measure_mono
  intro y hy
  refine ⟨⟨?_,ha⟩,tp.trans_lt hy.1,hy.2.trans (by linarith)⟩
  change Dist.dist (D.sweep.path (a,y)) z ≤ _
  have lk : Dist.dist y t ≤ r := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
    linarith [hy.2]
  rw [add_mul,one_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (((D.sweep.lip a).dist_le_mul y t).trans
    (mul_le_mul_of_nonneg_left lk (NNReal.coe_nonneg D.K))) hc)

theorem pair_off :
    ∀ᵐ i ∂D.ν.prod D.ν, D.x i.1 ≠ D.x i.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (D.mx.comp measurable_fst) (D.mx.comp measurable_snd)).compl).mpr
  exact Eventually.of_forall fun a => (D.differ a).mono fun _ h => Ne.symm h

def hit (z : Pt) (r : ℝ) (S T : Set A) :=
    (D.rank ∘ D.point) ⁻¹' Metric.closedBall z r ∩ (S ×ˢ T)

theorem capture (rl : r≤1) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    (ENNReal.ofReal r)^2 * D.ν.prod D.ν (D.hit z r S T) ≤
    D.passage (Metric.closedBall z (((D.K:ℝ)+1)*r) ×ˢ S) *
    D.passage (Metric.closedBall z (((D.K:ℝ)+1)*r) ×ˢ T) := by
  have h : D.ν.prod D.ν (D.hit z r S T) ≤
      D.ν.prod D.ν (D.stayed z r S ×ˢ D.stayed z r T) := by
    apply measure_mono_ae
    filter_upwards [D.pair_off] with i hi
    rintro ⟨hc,u,v⟩
    refine ⟨D.linger rl i.1 i.2 u hc,D.linger rl i.2 i.1 v ?_⟩
    change D.rank (D.point i.swap) ∈ Metric.closedBall z r
    rw [D.swap_point i hi]
    exact hc
  rw [Measure.prod_prod] at h
  refine (mul_le_mul_right h _).trans ?_
  rw [pow_two,mul_mul_mul_comm]
  exact mul_le_mul' (D.ticket hs) (D.ticket ht)

end
end Rect101.Shift.Cut.Sight.Cloud
