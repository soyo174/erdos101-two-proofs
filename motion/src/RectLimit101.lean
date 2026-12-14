import RectCosts101

/-! From the finite shift identity to the local determinant estimate
for corrected continuous fields with continuous specified partials. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

variable {v u : Pt} {x y g k r s w p f d : Fn} {Q R S : Set Pt}

/-- The derivative is taken only on the open part of R. -/
def Track (R : Set Pt) (v : Pt) (f d : Fn) :=
  ∀ z ∈ interior R, HasDerivAt (fun t : ℝ => f (z + t • v)) (d z) 0

theorem Track.along (df : Track R v f d) (z : Pt) (t : ℝ)
    (h : z+t • v ∈ interior R) :
    HasDerivAt (fun b : ℝ => f (z + b • v)) (d (z+t • v)) t := by
  have a := (df (z+t • v) h).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (by simp)
  simpa only [Function.comp_def, add_assoc, ← add_smul, add_sub_cancel, mul_one]
    using a

theorem Track.reverse (df : Track R v f d) : Track R (-v) f (-d) := by
  intro z hz
  have a := (df z hz).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).neg) (by simp)
  simpa only [Function.comp_def, Pi.neg_apply, neg_smul, smul_neg,mul_neg,mul_one] using a

theorem Track.limit (df : Track R v f d) {z : Pt} (hz : z ∈ interior R) :
    Tendsto (fun h : ℝ => dif h (h • v) f z) (𝓝[>] 0) (𝓝 (d z)) := by
  have a := (df z hz).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simpa only [zero_add,zero_smul,add_zero,smul_eq_mul,dif] using a

theorem back_eq (h : ℝ) (v : Pt) (f : Fn) (z : Pt) :
    back h (h • v) f z = -dif h (h • (-v)) f z := by
  simp only [back,dif,smul_neg,← sub_eq_add_neg]
  ring

theorem Track.back_limit (df : Track R v f d) {z : Pt} (hz : z ∈ interior R) :
    Tendsto (fun h : ℝ => back h (h • v) f z) (𝓝[>] 0) (𝓝 (d z)) := by
  simp_rw [back_eq]
  simpa only [Pi.neg_apply, neg_neg] using (df.reverse.limit hz).neg

theorem stay (cq : IsCompact Q) (sub : Q ⊆ interior R) (hv : ‖v‖ ≤ 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ Q, ∀ t ∈ Icc 0 h, z + t • v ∈ interior R := by
  obtain ⟨δ,hδ,room⟩ := cq.exists_thickening_subset_open isOpen_interior sub
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  intro z hz t ht
  apply room
  apply Metric.mem_thickening_iff.mpr
  refine ⟨z,hz,?_⟩
  rw [add_comm,dist_add_self_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right ht.1 hv).trans_lt (ht.2.trans_lt hh.2)

theorem Track.bounded (df : Track R v f d) (cd : Continuous d)
    (cq : IsCompact Q) (cr : IsCompact R) (sub : Q ⊆ interior R) (hv : ‖v‖ ≤ 1) :
    ∃ M : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ Q, |dif h (h • v) f z| ≤ M := by
  obtain ⟨M,bd⟩ := cr.exists_bound_of_continuousOn cd.continuousOn
  refine ⟨M,?_⟩
  filter_upwards [stay cq sub hv, self_mem_nhdsWithin] with h ok hh
  have pos : 0 < h := hh
  intro z hz
  have c : Continuous fun t : ℝ => d (z+t • v) :=
    cd.comp (continuous_const.add (continuous_id.smul continuous_const))
  have der : (∫ t in (0:ℝ)..h, d (z+t • v)) = f (z+h • v) - f z := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => f (z + t • v))
      (f' := fun t : ℝ => d (z+t • v)) (a := 0) (b := h)
      (fun t ht => df.along z t (ok z hz t (by rwa [uIcc_of_le pos.le] at ht)))
      (c.intervalIntegrable 0 h)
    simpa only [zero_smul,add_zero] using e
  have hb := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t : ℝ => |d (z+t • v)|) (g := fun _ => M) pos.le
    (c.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (fun t ht => by simpa only [Real.norm_eq_abs] using bd (z+t • v) (interior_subset (ok z hz t ht)))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  unfold dif
  rw [← der,abs_mul,abs_inv,abs_of_pos pos]
  exact (inv_mul_le_iff₀ pos).mpr
    ((intervalIntegral.abs_integral_le_integral_abs pos.le).trans hb)

theorem Track.back_bounded (df : Track R v f d) (cd : Continuous d)
    (cq : IsCompact Q) (cr : IsCompact R) (sub : Q ⊆ interior R) (hv : ‖v‖ ≤ 1) :
    ∃ M : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ Q, |back h (h • v) f z| ≤ M := by
  simp_rw [back_eq,abs_neg]
  exact df.reverse.bounded cd.neg cq cr sub (by rwa [norm_neg])

variable {A B dx dy dg dk : Fn}

theorem grad_limit (cq : IsCompact Q) (cr : IsCompact R) (sub : Q ⊆ interior R)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (cx : Continuous x) (cy : Continuous y)
    (ca : Continuous A) (tx : Track R v A dx) (ty : Track R u A dy)
    (cdx : Continuous dx) (cdy : Continuous dy) :
    Tendsto (fun h : ℝ => ∫ z in Q, gradError h (h • v) (h • u) x y A z)
      (𝓝[>] 0) (𝓝 (∫ z in Q, (|x z - dx z| + |y z - dy z|))) := by
  obtain ⟨M,bx⟩ := tx.bounded cdx cq cr sub hv
  obtain ⟨N,by'⟩ := ty.bounded cdy cq cr sub hu
  obtain ⟨J,xx⟩ := cq.exists_bound_of_continuousOn cx.continuousOn
  obtain ⟨K,yy⟩ := cq.exists_bound_of_continuousOn cy.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => J + M + (K + N))
  · exact Eventually.of_forall fun _ => (grad_cont cx cy ca).aestronglyMeasurable
  · filter_upwards [bx,by'] with h ah bh
    filter_upwards [ae_restrict_mem cq.measurableSet] with z hz
    have p := xx z hz
    have q := yy z hz
    rw [Real.norm_eq_abs] at p q
    rw [Real.norm_eq_abs,gradError,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact add_le_add ((abs_sub _ _).trans (add_le_add p (ah z hz)))
      ((abs_sub _ _).trans (add_le_add q (bh z hz)))
  · exact continuous_const.continuousOn.integrableOn_compact cq
  · filter_upwards [ae_restrict_mem cq.measurableSet] with z hz
    exact (tendsto_const_nhds.sub (tx.limit (sub hz))).abs.add
      (tendsto_const_nhds.sub (ty.limit (sub hz))).abs

theorem div_limit (cq : IsCompact Q) (cr : IsCompact R) (sub : Q ⊆ interior R)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (cg : Continuous g) (ck : Continuous k)
    (tg : Track R v g dg) (tk : Track R u k dk)
    (cdg : Continuous dg) (cdk : Continuous dk) :
    Tendsto (fun h : ℝ => ∫ z in Q, divError h (h • v) (h • u) g k z)
      (𝓝[>] 0) (𝓝 (∫ z in Q, |dg z + dk z|)) := by
  obtain ⟨M,bg⟩ := tg.back_bounded cdg cq cr sub hv
  obtain ⟨N,bk⟩ := tk.back_bounded cdk cq cr sub hu
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M+N)
  · exact Eventually.of_forall fun _ => (div_cont cg ck).aestronglyMeasurable
  · filter_upwards [bg,bk] with h ah bh
    filter_upwards [ae_restrict_mem cq.measurableSet] with z hz
    rw [Real.norm_eq_abs,divError,abs_abs]
    exact (abs_add_le _ _).trans (add_le_add (ah z hz) (bh z hz))
  · exact continuous_const.continuousOn.integrableOn_compact cq
  · filter_upwards [ae_restrict_mem cq.measurableSet] with z hz
    exact ((tg.back_limit (sub hz)).add (tk.back_limit (sub hz))).abs

theorem safe_eventually (cq : IsCompact Q)
    (closed : tsupport w ⊆ interior Q) (hv : ‖v‖ ≤ 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Safe Q (h • v) w := by
  have cs : IsCompact (tsupport w) := cq.of_isClosed_subset (isClosed_tsupport w)
    (closed.trans interior_subset)
  filter_upwards [stay cs closed (v := -v) (by rwa [norm_neg]),self_mem_nhdsWithin] with h ok hh
  have pos : 0 < h := hh
  intro z hz
  constructor
  · by_contra e
    exact hz (interior_subset (closed (subset_tsupport w (show z ∈ Function.support w from e))))
  · by_contra e
    have ht := subset_tsupport w (show z+h • v ∈ Function.support w from e)
    have b := ok _ ht h (right_mem_Icc.mpr pos.le)
    rw [smul_neg,← sub_eq_add_neg,add_sub_cancel_right] at b
    exact hz (interior_subset b)

def Lip (C : ℝ) (f : Fn) := ∀ z t, |f z - f t| ≤ C * ‖z - t‖

theorem Lip.bill {C h : ℝ} (hf : Lip C f) (hc : 0 ≤ C) (hv : ‖v‖ ≤ 1)
    (hh : 0 < h) (z : Pt) : |dif h (h • v) f z| ≤ C := by
  have h' := hf (z+h • v) z
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at h'
  unfold dif
  rw [abs_mul, abs_inv, abs_of_pos hh]
  apply (inv_mul_le_iff₀ hh).mpr
  rw [mul_comm]
  exact h'.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le hv) hc)

theorem Lip.cont {C : ℝ} (hf : Lip C f) (hc : 0 ≤ C) : Continuous f := by
  have t : LipschitzWith ⟨C,hc⟩ f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z y
    rw [Real.dist_eq,dist_eq_norm]
    exact hf z y
  exact t.continuous

/-- Classical local comparison. The first potential has continuous
directional derivatives dx,dy on the open interior of R. The corrected
second field only needs the *diagonal* classical partials dg,dk there.
Absolute errors and the cancellation inside the divergence are preserved. -/
theorem local_compare {C D : ℝ}
    (cq : IsCompact Q) (cR : IsCompact R) (ms : MeasurableSet S)
    (sub : Q ⊆ interior R) (closed : tsupport w ⊆ interior Q)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (cx : Continuous x) (cy : Continuous y) (ca : Continuous A)
    (cg : Continuous g) (ck : Continuous k) (cr : Continuous r) (cs : Continuous s)
    (cdx : Continuous dx) (cdy : Continuous dy) (cdg : Continuous dg) (cdk : Continuous dk)
    (tx : Track R v A dx) (ty : Track R u A dy)
    (tg : Track R v (g-r) dg) (tk : Track R u (k-s) dk)
    (hc : 0 ≤ C) (lw : Lip C w) (lb : Lip C B) (eq : EqOn B A S)
    (bd : ∀ z ∈ Q, |x z| ≤ C ∧ |y z| ≤ C ∧ |w z| ≤ C ∧ |g z| ≤ C ∧ |k z| ≤ C)
    (small : ∀ z ∈ R, |B z| ≤ D) :
    |∫ z in Q, wedge w x y g k z| ≤
      C*C * (((∫ z in Q, (|x z - dx z| + |y z - dy z|)) +
        4 * volume.real (R \ S) * (C+C)) + ∫ z in Q, amounts r s z) +
      C*D * ((∫ z in Q, |dg z + dk z|) +
        (volume.real Q * (2*C) + ∫ z in Q, amounts r s z)) := by
  have a := grad_limit cq cR sub hv hu cx cy ca tx ty cdx cdy
  have b := div_limit cq cR sub hv hu (cg.sub cr) (ck.sub cs) tg tk cdg cdk
  apply ge_of_tendsto ((((a.add_const (4 * volume.real (R \ S) * (C+C))).add_const
    (∫ z in Q, amounts r s z)).const_mul (C*C)).add
    ((b.add_const (volume.real Q * (2*C) + ∫ z in Q, amounts r s z)).const_mul (C*D)))
  filter_upwards [stay cq sub hv, stay cq sub hu, safe_eventually cq closed hv,
    safe_eventually cq closed hu,self_mem_nhdsWithin] with h av au sv su hh
  have hp : 0 < h := hh
  have mv (z : Pt) (hz : z ∈ Q) := interior_subset (av z hz h (right_mem_Icc.mpr hp.le))
  have mu (z : Pt) (hz : z ∈ Q) := interior_subset (au z hz h (right_mem_Icc.mpr hp.le))
  apply compare cq cR ms (sub.trans interior_subset) mv mu sv su (lw.cont hc) cx cy ca
    (lb.cont hc) eq cg ck cr cs hc (fun z e => (bd z e).1) (fun z e => (bd z e).2.1)
  intro z hz
  obtain ⟨_,_,tw,gg,kk⟩ := bd z hz
  exact ⟨tw,lw.bill hc hv hp z,lw.bill hc hu hp z,lb.bill hc hv hp z,
    lb.bill hc hu hp z,gg,kk,small z (interior_subset (sub hz)),small _ (mv z hz),
    small _ (mu z hz)⟩

end
end Rect101.Shift
