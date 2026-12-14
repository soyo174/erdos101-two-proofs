import RectAxial101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

/-- Exact targets can be approached even for sets that are not known
to be measurable. Differentiation is used only on their closures. -/
def Packed (U : Set Pt) (z : Pt) : Prop :=
  ∀ v : Pt, ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ x ∈ U, ‖x-(z+r • v)‖ < ε*r

theorem packed_ae (U : Set Pt) : ∀ᵐ z ∂volume, z ∈ U → Packed U z := by
  let V := (closure U)ᶜ
  have mv : MeasurableSet V := isClosed_closure.measurableSet.compl
  let μ : Measure Pt := volume.restrict V
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,Measure.rnDeriv_restrict_self
    volume mv] with z hd hi
  intro hz v ε ep
  have nz : z ∉ V := fun h => h (subset_closure hz)
  have eq : μ.rnDeriv volume z = 0 := hi.trans (indicator_of_notMem nz _)
  rw [eq] at hd
  let a := ε/2
  let L := ‖v‖+a
  have ap : 0 < a := half_pos ep
  have lp : 0 < L := add_pos_of_nonneg_of_pos (norm_nonneg _) ap
  have tl : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul L
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos lp hr
  have l := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd).comp tl
  rw [ENNReal.toReal_zero] at l
  filter_upwards [(tendsto_order.mp l).2 (a^2/L^2) (by positivity),
    self_mem_nhdsWithin] with r h hr
  have rp : 0 < r := hr
  by_contra! no
  have inc : Metric.closedBall (z+r • v) (a*r) ⊆ Metric.closedBall z (L*r) ∩ V := by
    intro y hy
    have d : Dist.dist y (z+r • v) ≤ a*r := hy
    constructor
    · apply (dist_triangle y (z+r • v) z).trans
      rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      unfold L
      rw [dist_eq_norm] at d
      linarith
    · intro hv
      obtain ⟨x,hx,s⟩ := Metric.mem_closure_iff.mp hv (a*r) (mul_pos ap rp)
      rw [dist_comm] at s
      have u := (dist_triangle x y (z+r • v)).trans_lt (add_lt_add_of_lt_of_le s d)
      rw [dist_eq_norm] at u
      have ne := no x hx
      unfold a at u
      linarith
  have b : volume.real (Metric.closedBall (z+r • v) (a*r)) ≤
      μ.real (Metric.closedBall z (L*r)) := by
    unfold μ
    rw [Measure.real,Measure.real,Measure.restrict_apply' mv]
    exact ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt
      measure_closedBall_lt_top).ne (measure_mono inc)
  change (μ (Metric.closedBall z (L*r)) / volume (Metric.closedBall z (L*r))).toReal < _ at h
  rw [ENNReal.toReal_div] at h
  change μ.real (Metric.closedBall z (L*r)) / volume.real (Metric.closedBall z (L*r)) < _ at h
  have e : Module.finrank ℝ Pt = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  rw [Measure.addHaar_real_closedBall volume _ (mul_pos ap rp).le,e] at b
  rw [Measure.addHaar_real_closedBall volume _ (mul_pos lp rp).le,e] at h
  change (a*r)^2 * unitArea ≤ _ at b
  change _ / ((L*r)^2 * unitArea) < _ at h
  have c := unitArea_pos
  field_simp at h
  linarith only [b,h]

def Reaches {X Y : Type} [TopologicalSpace Y]
    (R : X → Pt) (F : X → Y) (w : Pt) :=
  ∀ i : X, R i = w → ∀ v : Pt, ∃ j : ℝ → X,
    Tendsto (fun r => r⁻¹ • (R (j r) - w)) (𝓝[>] (0:ℝ)) (𝓝 v) ∧
    Tendsto (fun r => F (j r)) (𝓝[>] (0:ℝ)) (𝓝 (F i))

theorem reaches_ae {X Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] (R : X → Pt) (F : X → Y) :
    ∀ᵐ w ∂volume, Reaches R F w := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨y,d⟩ := TopologicalSpace.exists_dense_seq Y
  let U (m n : ℕ) := R '' (F ⁻¹' Metric.ball (y m) (1/(n+1:ℝ)))
  have h : ∀ᵐ w ∂volume, ∀ m n, w ∈ U m n → Packed (U m n) w :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => packed_ae _
  filter_upwards [h] with w hw
  intro i ei v
  let E (r : ℝ) (x : X) := max (Dist.dist (r⁻¹ • (R x - w)) v) (Dist.dist (F x) (F i))
  have : Nonempty X := ⟨i⟩
  have a (r : ℝ) : ∃ x, 0<r → E r x < (⨅ u, E r u)+r := by
    by_cases p : 0 < r
    · obtain ⟨x,hx⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ u,E r u) p)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨i,fun v => False.elim (p v)⟩
  choose j hj using a
  have ev (ε : ℝ) (ep : 0<ε) : ∀ᶠ r : ℝ in 𝓝[>] 0, E r (j r) < ε := by
    have te : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := ((tendsto_order.mp te).2 _ (by linarith : 0<ε/4)).exists
    obtain ⟨m,hm⟩ := d.exists_dist_lt (F i) (by positivity : 0<1/(n+1:ℝ))
    have hw' : w ∈ U m n := ⟨i,hm,ei⟩
    filter_upwards [hw m n hw' v _ (half_pos ep),Ioo_mem_nhdsGT (half_pos ep)] with r hq hr
    obtain ⟨_,⟨k,hk,rfl⟩,e⟩ := hq
    have er : E r k < ε/2 := by
      apply max_lt
      · have p : 0 < r := hr.1
        rw [dist_eq_norm,show r⁻¹ • (R k - w) - v = r⁻¹ • (R k-(w+r • v)) by
          rw [← sub_sub,smul_sub _ (R k - w) _,inv_smul_smul₀ p.ne'],norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr p),inv_mul_lt_iff₀ p,mul_comm]
        exact e
      · have kl : Dist.dist (F k) (y m) < 1/(n+1:ℝ) := hk
        exact (dist_triangle_right _ _ (y m)).trans_lt (by linarith)
    have l : (⨅ u,E r u) ≤ E r k :=
      ciInf_le (show BddBelow (range (E r)) from
        ⟨0,by rintro _ ⟨_,rfl⟩; exact (dist_nonneg.trans (le_max_left _ _))⟩) k
    exact (hj r hr.1).trans (by linarith [hr.2])
  exact ⟨j,Metric.tendsto_nhds.mpr fun ε ep => (ev ε ep).mono fun _ h => (max_lt_iff.mp h).1,
    Metric.tendsto_nhds.mpr fun ε ep => (ev ε ep).mono fun _ h => (max_lt_iff.mp h).2⟩

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

abbrev Shot := {i : A × A // D.GoodLeaf i}
def probe (i : D.Shot) := D.rank (D.point i.1)
def secant (i : D.Shot) : C(ℝ,Pt) :=
  ⟨dslope (fun t => D.sweep.path (i.val.1,t)) (D.quant i.val),
   continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨(D.sweep.lip _).continuous.continuousOn,i.property.2.2.2.2.differentiableAt⟩)⟩
def logbook (i : D.Shot) := (D.x i.val.1,D.quant i.val,D.secant i)

theorem log_ae : ∀ᵐ w ∂volume, Reaches D.probe D.logbook w := reaches_ae _ _

theorem secant_eval (i : D.Shot) :
    D.secant i (D.quant i.val) = D.tangent i.val := dslope_same _ _

theorem secant_path (i : D.Shot) (h : ℝ) :
    D.sweep.path (i.val.1,D.quant i.val+h) =
       D.probe i + h • D.secant i (D.quant i.val+h) := by
  have e := sub_smul_dslope (fun t => D.sweep.path (i.val.1,t))
    (D.quant i.val) (D.quant i.val+h)
  rw [add_sub_cancel_left] at e
  exact (eq_add_of_sub_eq' e.symm).trans
    (by rw [probe,D.rank_params]; rfl)

end
end Rect101.Shift.Cut.Sight.Cloud
