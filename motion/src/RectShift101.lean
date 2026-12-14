import RectFlux101

/-! Finite shifts for the rectangle determinant. No derivative is taken of
a Lipschitz extension, and no integration by parts with a nonsmooth test
is assumed. The two shifts can be arbitrary, even at this finite stage. -/
namespace Rect101.Shift
open MeasureTheory Set
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Fn := Pt → ℝ

def dif (h : ℝ) (v : Pt) (p : Fn) (z : Pt) := h⁻¹ * (p (z+v) - p z)
def back (h : ℝ) (v : Pt) (g : Fn) (z : Pt) := h⁻¹ * (g z - g (z-v))
def leg (h : ℝ) (v : Pt) (w p g : Fn) (z : Pt) :=
  w z * dif h v p z * g z + w z * p z * back h v g z +
  dif h v w z * p (z+v) * g z

variable {h : ℝ} {v u : Pt} {w p g k : Fn} {Q : Set Pt}

theorem translate (v : Pt) (g : Fn) : (∫ z, g (z+v)) = ∫ z, g z := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (measurePreserving_add_right _ v).integral_comp
    (Homeomorph.addRight v).measurableEmbedding g

theorem edge (h : ℝ) (v : Pt) (w p g : Fn) (z : Pt) :
    leg h v w p g z =
      (h⁻¹ * w (z+v) * p (z+v) * g (z+v-v)) - (h⁻¹ * w z * p z * g (z-v)) := by
  rw [add_sub_cancel_right]
  unfold leg dif back
  ring

/-- Both the original and translated test vanish off Q. -/
def Safe (Q : Set Pt) (v : Pt) (w : Fn) :=
  ∀ z ∉ Q, w z = 0 ∧ w (z+v) = 0

theorem zero_leg (cq : IsCompact Q) (cw : Continuous w) (cp : Continuous p)
    (cg : Continuous g) (s : Safe Q v w) : (∫ z in Q, leg h v w p g z) = 0 := by
  let a : Fn := fun z => h⁻¹ * w z * p z * g (z-v)
  have eq : leg h v w p g = fun z => a (z+v) - a z := funext (edge h v w p g)
  have ca : Continuous a := ((continuous_const.mul cw).mul cp).mul
    (cg.comp (continuous_id.sub continuous_const))
  have cv : Continuous fun z => a (z+v) :=
    ca.comp (continuous_id.add continuous_const)
  have za (z : Pt) (hz : z ∉ Q) : a z = 0 := by simp only [a,(s z hz).1,mul_zero,zero_mul]
  have zb (z : Pt) (hz : z ∉ Q) : a (z+v) = 0 := by simp only [a,(s z hz).2,mul_zero,zero_mul]
  rw [eq,integral_sub (cv.continuousOn.integrableOn_compact cq)
    (ca.continuousOn.integrableOn_compact cq),
    setIntegral_eq_integral_of_forall_compl_eq_zero zb,
    setIntegral_eq_integral_of_forall_compl_eq_zero za,translate,sub_self]

theorem cont_leg (cw : Continuous w) (cp : Continuous p) (cg : Continuous g) :
    Continuous (leg h v w p g) := by
  unfold leg dif back
  have t : Continuous fun z => z+v := continuous_id.add continuous_const
  have b : Continuous fun z => z-v := continuous_id.sub continuous_const
  exact (((cw.mul (continuous_const.mul ((cp.comp t).sub cp))).mul cg).add
    ((cw.mul cp).mul (continuous_const.mul (cg.sub (cg.comp b))))).add
      (((continuous_const.mul ((cw.comp t).sub cw)).mul (cp.comp t)).mul cg)

/-- The two rotated components of F_j-F_k are x,y.  The corrected second
field is g-r,k-s.  Typically p=B_j-B_k and w is a test supported in the
interior of Q.  The sign convention is (-b,a) dot (g,k) = det(F,G). -/
def wedge (w x y g k : Fn) (z : Pt) := w z * (x z * g z + y z * k z)
def residue (h : ℝ) (v u : Pt) (w p x y g k r s : Fn) (z : Pt) :=
  wedge w x y g k z -
    (leg h v w p (g-r) z + leg h u w p (k-s) z)

variable {x y r s : Fn}

theorem div_transfer (cq : IsCompact Q) (cw : Continuous w) (cp : Continuous p)
    (cx : Continuous x) (cy : Continuous y) (cg : Continuous g) (ck : Continuous k)
    (cr : Continuous r) (cs : Continuous s) (sv : Safe Q v w) (su : Safe Q u w) :
    (∫ z in Q, wedge w x y g k z) =
      ∫ z in Q, residue h v u w p x y g k r s z := by
  have c : Continuous (wedge w x y g k) := cw.mul ((cx.mul cg).add (cy.mul ck))
  have a : Continuous (leg h v w p (g-r)) := cont_leg cw cp (cg.sub cr)
  have b : Continuous (leg h u w p (k-s)) := cont_leg cw cp (ck.sub cs)
  have d : Continuous (fun z => leg h v w p (g-r) z + leg h u w p (k-s) z) := a.add b
  unfold residue
  rw [integral_sub (c.continuousOn.integrableOn_compact cq)
    (d.continuousOn.integrableOn_compact cq),
    integral_add (a.continuousOn.integrableOn_compact cq)
      (b.continuousOn.integrableOn_compact cq),
    zero_leg cq cw cp (cg.sub cr) sv,zero_leg cq cw cp (ck.sub cs) su,add_zero,sub_zero]

theorem expand (h : ℝ) (v u : Pt) (w p x y g k r s : Fn) (z : Pt) :
    residue h v u w p x y g k r s z =
      (w z * ((x z - dif h v p z) * g z) + w z * ((y z - dif h u p z) * k z)) +
      (w z * (dif h v p z * r z) + w z * (dif h u p z * s z)) -
      w z * p z * (back h v (g-r) z + back h u (k-s) z) -
      (dif h v w z * p (z+v) * (g z-r z) + dif h u w z * p (z+u) * (k z-s z)) := by
  simp only [residue,wedge,leg,Pi.sub_apply]
  ring

def gradError (h : ℝ) (v u : Pt) (x y p : Fn) (z : Pt) :=
  |x z - dif h v p z| + |y z - dif h u p z|
def amounts (r s : Fn) (z : Pt) := |r z| + |s z|
def divError (h : ℝ) (v u : Pt) (g k : Fn) (z : Pt) :=
  |back h v g z + back h u k z|

structure Control (C D h : ℝ) (v u : Pt) (w p g k : Fn) (z : Pt) : Prop where
  wt : |w z| ≤ C
  test₁ : |dif h v w z| ≤ C
  test₂ : |dif h u w z| ≤ C
  grad₁ : |dif h v p z| ≤ C
  grad₂ : |dif h u p z| ≤ C
  field₁ : |g z| ≤ C
  field₂ : |k z| ≤ C
  small : |p z| ≤ D
  small₁ : |p (z+v)| ≤ D
  small₂ : |p (z+u)| ≤ D

theorem trio {a b c A B T : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ T) :
    |a * b * c| ≤ A * B * T := by
  rw [abs_mul,abs_mul]
  have p := (abs_nonneg a).trans ha
  have q := (abs_nonneg b).trans hb
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) p) hc (abs_nonneg _) (mul_nonneg p q)

theorem point {C D : ℝ} (z : Pt) (ctrl : Control C D h v u w p g k z) :
    |residue h v u w p x y g k r s z| ≤
      C*C * (gradError h v u x y p z + amounts r s z) +
      C*D * (divError h v u (g-r) (k-s) z + (2*C + amounts r s z)) := by
  rw [expand]
  have a := trio ctrl.wt (le_refl |x z - dif h v p z|) ctrl.field₁
  have b := trio ctrl.wt (le_refl |y z - dif h u p z|) ctrl.field₂
  have c := trio ctrl.wt ctrl.grad₁ (le_refl |r z|)
  have d := trio ctrl.wt ctrl.grad₂ (le_refl |s z|)
  have e := trio ctrl.wt ctrl.small (le_refl |back h v (g-r) z + back h u (k-s) z|)
  have t := trio ctrl.test₁ ctrl.small₁
    ((abs_sub (g z) (r z)).trans (add_le_add_left ctrl.field₁ _))
  have q := trio ctrl.test₂ ctrl.small₂
    ((abs_sub (k z) (s z)).trans (add_le_add_left ctrl.field₂ _))
  simp only [← mul_assoc,gradError,amounts,divError]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add a b))
      ((abs_add_le _ _).trans (add_le_add c d)))) e))
    ((abs_add_le _ _).trans (add_le_add t q))).trans ?_
  exact le_of_eq (by ring)

theorem grad_cont (cx : Continuous x) (cy : Continuous y) (cp : Continuous p) :
    Continuous (gradError h v u x y p) :=
  (cx.sub (continuous_const.mul
    ((cp.comp (continuous_id.add continuous_const)).sub cp))).abs.add
    (cy.sub (continuous_const.mul
    ((cp.comp (continuous_id.add continuous_const)).sub cp))).abs

theorem div_cont (cg : Continuous g) (ck : Continuous k) :
    Continuous (divError h v u g k) :=
  ((continuous_const.mul (cg.sub (cg.comp (continuous_id.sub continuous_const)))).add
   (continuous_const.mul (ck.sub (ck.comp (continuous_id.sub continuous_const))))).abs

theorem sum_bill {C D : ℝ} {E T M : Fn} (cq : IsCompact Q)
    (ce : Continuous E) (ct : Continuous T) (cm : Continuous M) :
    (∫ z in Q, (C*C * (E z + T z) + C*D * (M z + (2*C + T z)))) =
      C*C * ((∫ z in Q, E z) + ∫ z in Q, T z) +
      C*D * ((∫ z in Q, M z) + (volume.real Q * (2*C) + ∫ z in Q, T z)) := by
  have ie : Integrable E (volume.restrict Q) := ce.continuousOn.integrableOn_compact cq
  have it : Integrable T (volume.restrict Q) := ct.continuousOn.integrableOn_compact cq
  have im : Integrable M (volume.restrict Q) := cm.continuousOn.integrableOn_compact cq
  have ic : Integrable (fun _ => 2*C) (volume.restrict Q) :=
    continuous_const.continuousOn.integrableOn_compact cq
  have iet : Integrable (fun z => E z + T z) (volume.restrict Q) := ie.add it
  have ict : Integrable (fun z => 2*C + T z) (volume.restrict Q) := ic.add it
  have imct : Integrable (fun z => M z + (2*C + T z)) (volume.restrict Q) := im.add ict
  rw [integral_add (iet.const_mul (C*C))
      (imct.const_mul (C*D)), integral_const_mul, integral_const_mul,
    integral_add ie it, integral_add im ict, integral_add ic it,
    setIntegral_const,smul_eq_mul]

/-- Uniform finite-shift estimate; there are no derivative, integrability,
weak-limit or monotonicity premises.  The smallness parameters j,k enter
only through the displacement p and the three L¹ bills. -/
theorem determinant {C D : ℝ} (cq : IsCompact Q)
    (cw : Continuous w) (cp : Continuous p) (cx : Continuous x) (cy : Continuous y)
    (cg : Continuous g) (ck : Continuous k) (cr : Continuous r) (cs : Continuous s)
    (sv : Safe Q v w) (su : Safe Q u w)
    (ctrl : ∀ z ∈ Q, Control C D h v u w p g k z) :
    |∫ z in Q, wedge w x y g k z| ≤
      C*C * ((∫ z in Q, gradError h v u x y p z) + ∫ z in Q, amounts r s z) +
      C*D * ((∫ z in Q, divError h v u (g-r) (k-s) z) +
        (volume.real Q * (2*C) + ∫ z in Q, amounts r s z)) := by
  have ce : Continuous (gradError h v u x y p) := grad_cont cx cy cp
  have ct : Continuous (amounts r s) := cr.abs.add cs.abs
  have cm : Continuous (divError h v u (g-r) (k-s)) := div_cont (cg.sub cr) (ck.sub cs)
  rw [div_transfer (h := h) cq cw cp cx cy cg ck cr cs sv su,← sum_bill cq ce ct cm]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => abs_nonneg _) ?_ ?_)
  · exact ((continuous_const.mul (ce.add ct)).add
      (continuous_const.mul (cm.add (continuous_const.add ct)))).continuousOn.integrableOn_compact cq
  · filter_upwards [ae_restrict_mem cq.measurableSet] with z hz
    exact point z (ctrl z hz)

end
end Rect101.Shift
