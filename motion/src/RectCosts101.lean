import RectShift101

/-! The record truncation can be used directly with finite shifts.
The error bound is in area; no derivative of B is needed. -/
namespace Rect101.Shift
open MeasureTheory Set
noncomputable section

variable {h C : ℝ} {v u : Pt} {x y A B : Fn} {Q R S : Set Pt}

theorem inv (v : Pt) : MeasurePreserving (fun z => z + v) volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact measurePreserving_add_right _ v

theorem charge {a b : Fn} {T : Set Pt} (cq : IsCompact Q) (mt : MeasurableSet T)
    (ca : Continuous a) (cb : Continuous b) (le : ∀ z ∈ Q, a z ≤ b z + C)
    (eq : ∀ z ∈ Q, z ∉ T → a z = b z) :
    (∫ z in Q, a z) ≤ (∫ z in Q, b z) + volume.real (Q ∩ T) * C := by
  have ai : IntegrableOn a Q := ca.continuousOn.integrableOn_compact cq
  have bi : IntegrableOn b Q := cb.continuousOn.integrableOn_compact cq
  let d : Fn := T.indicator (fun _ => C)
  have dc : Integrable (fun _ => C) (volume.restrict Q) :=
    continuous_const.continuousOn.integrableOn_compact cq
  have di : IntegrableOn d Q := dc.indicator mt
  have total : IntegrableOn (fun z => b z + d z) Q := bi.add di
  have bound : ∀ z ∈ Q, a z ≤ b z + d z := by
    intro z hz
    by_cases p : z ∈ T
    · rw [show d z = C from indicator_of_mem p _]
      exact le z hz
    · simp only [d,indicator_of_notMem p, add_zero, eq z hz p, le_refl]
  refine (setIntegral_mono_on ai total cq.measurableSet bound).trans_eq ?_
  rw [integral_add bi di]
  unfold d
  rw [setIntegral_indicator mt,setIntegral_const,smul_eq_mul]

theorem dif_cont (c : Continuous A) : Continuous (dif h v A) :=
  continuous_const.mul ((c.comp (continuous_id.add continuous_const)).sub c)

theorem one_axis (cq : IsCompact Q) (cr : IsCompact R) (ms : MeasurableSet S)
    (incl : Q ⊆ R) (move : ∀ z ∈ Q, z+v ∈ R)
    (cx : Continuous x) (ca : Continuous A) (cb : Continuous B)
    (eq : EqOn B A S) (hc : 0 ≤ C)
    (bnd : ∀ z ∈ Q, |x z - dif h v B z| ≤ C) :
    (∫ z in Q, |x z - dif h v B z|) ≤
      (∫ z in Q, |x z - dif h v A z|) + 2 * volume.real (R \ S) * C := by
  let T := R \ S
  let U := (fun z => z+v) ⁻¹' T
  have mt : MeasurableSet T := cr.measurableSet.diff ms
  have mu : MeasurableSet U := mt.preimage (inv v).measurable
  have qt : Q ∩ (T ∪ U) ⊆ T ∪ U := inter_subset_right
  have ft : volume T ≠ ⊤ := ne_top_of_le_ne_top cr.measure_ne_top
    (measure_mono sdiff_subset)
  have fu : volume U ≠ ⊤ := ((inv v).measure_preimage mt.nullMeasurableSet).trans_ne ft
  have val : volume.real U = volume.real T :=
    (inv v).measureReal_preimage mt.nullMeasurableSet
  have cost : volume.real (Q ∩ (T ∪ U)) ≤ 2 * volume.real T := by
    refine (measureReal_mono qt (measure_union_ne_top ft fu)).trans ?_
    exact (measureReal_union_le T U).trans_eq (by rw [val,two_mul])
  refine le_trans (charge (C := C) cq (mt.union mu)
    (cx.sub (dif_cont cb)).abs (cx.sub (dif_cont ca)).abs ?_ ?_)
    (add_le_add_right (mul_le_mul_of_nonneg_right cost hc) _)
  · intro z hz
    exact (bnd z hz).trans (le_add_of_nonneg_left (abs_nonneg _))
  · intro z hz good
    have a : z ∈ S := by
      by_contra bad
      exact good (Or.inl ⟨incl hz,bad⟩)
    have b : z+v ∈ S := by
      by_contra bad
      exact good (Or.inr ⟨move z hz,bad⟩)
    simp only [Pi.sub_apply,dif,eq a,eq b]

theorem two_axes (cq : IsCompact Q) (cr : IsCompact R) (ms : MeasurableSet S)
    (incl : Q ⊆ R) (mv : ∀ z ∈ Q, z+v ∈ R) (mu : ∀ z ∈ Q, z+u ∈ R)
    (cx : Continuous x) (cy : Continuous y) (ca : Continuous A) (cb : Continuous B)
    (eq : EqOn B A S) (hc : 0 ≤ C)
    (bx : ∀ z ∈ Q, |x z - dif h v B z| ≤ C)
    (by' : ∀ z ∈ Q, |y z - dif h u B z| ≤ C) :
    (∫ z in Q, gradError h v u x y B z) ≤
      (∫ z in Q, gradError h v u x y A z) + 4 * volume.real (R \ S) * C := by
  have cost (p : Fn) (cp : Continuous p) :
      (∫ z in Q, gradError h v u x y p z) =
        (∫ z in Q, |x z - dif h v p z|) + ∫ z in Q, |y z - dif h u p z| :=
    integral_add ((cx.sub (dif_cont cp)).abs.continuousOn.integrableOn_compact cq)
      ((cy.sub (dif_cont cp)).abs.continuousOn.integrableOn_compact cq)
  rw [cost B cb,cost A ca]
  linarith only [one_axis cq cr ms incl mv cx ca cb eq hc bx,
    one_axis cq cr ms incl mu cy ca cb eq hc by']

/-- The scalar offset in a Lipschitz potential has no effect on the
estimates: subtract the *same* constant from the primitive. -/
theorem constant_free (h : ℝ) (v : Pt) (A : Fn) (d : ℝ) :
    dif h v (fun z => A z - d) = dif h v A := by
  funext z
  unfold dif
  rw [sub_sub_sub_cancel_right]

/-- Finite analytic form of the rectangle div-curl transfer. Choose
A=A_j−A_k normalized, B=B_j−B_k with the same normalizations, and S the
intersection of the two record sets. The gradient cost below uses A (a
classical primitive), not B (a Lipschitz extension). -/
theorem compare {w g k r s : Fn} {D : ℝ}
    (cq : IsCompact Q) (cR : IsCompact R) (ms : MeasurableSet S)
    (incl : Q ⊆ R) (mv : ∀ z ∈ Q, z+v ∈ R) (mu : ∀ z ∈ Q, z+u ∈ R)
    (sv : Safe Q v w) (su : Safe Q u w)
    (cw : Continuous w) (cx : Continuous x) (cy : Continuous y)
    (ca : Continuous A) (cb : Continuous B) (eq : EqOn B A S)
    (cg : Continuous g) (ck : Continuous k) (cr : Continuous r) (cs : Continuous s)
    (hc : 0 ≤ C) (bx : ∀ z ∈ Q, |x z| ≤ C) (by' : ∀ z ∈ Q, |y z| ≤ C)
    (ctrl : ∀ z ∈ Q, Control C D h v u w B g k z) :
    |∫ z in Q, wedge w x y g k z| ≤
      C*C * (((∫ z in Q, gradError h v u x y A z) +
        4 * volume.real (R \ S) * (C+C)) + ∫ z in Q, amounts r s z) +
      C*D * ((∫ z in Q, divError h v u (g-r) (k-s) z) +
        (volume.real Q * (2*C) + ∫ z in Q, amounts r s z)) := by
  have lev (z : Pt) (hz : z ∈ Q) : |x z - dif h v B z| ≤ C+C :=
    (abs_sub _ _).trans (add_le_add (bx z hz) (ctrl z hz).grad₁)
  have leu (z : Pt) (hz : z ∈ Q) : |y z - dif h u B z| ≤ C+C :=
    (abs_sub _ _).trans (add_le_add (by' z hz) (ctrl z hz).grad₂)
  have e := two_axes cq cR ms incl mv mu cx cy ca cb eq (add_nonneg hc hc) lev leu
  exact (determinant cq cw cb cx cy cg ck cr cs sv su ctrl).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left e _) (mul_self_nonneg C)) _)

end
end Rect101.Shift
