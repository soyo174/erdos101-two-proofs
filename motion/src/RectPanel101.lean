import RectLimit101

/-! Dimension-two smooth current and record potential interface. -/
namespace Rect101.Shift
open MeasureTheory Set
noncomputable section

def e₁ : Pt := (1,0)
def e₂ : Pt := (0,1)

theorem norm₁ : ‖e₁‖ ≤ 1 := by simp [e₁,Prod.norm_def]
theorem norm₂ : ‖e₂‖ ≤ 1 := by simp [e₂,Prod.norm_def]

variable {W H C : ℝ}
abbrev out (a : Plane) : Fn := Function.uncurry a

theorem track₁ {a f : Plane} (ha : ∀ x ∈ Ioo 0 W, ∀ y ∈ Ioo 0 H,
    HasDerivAt (fun s => a s y) (f x y) x) : Track (rect W H) e₁ (out a) (out f) := by
  rintro ⟨x,y⟩ h
  simp only [rect, interior_prod_eq,interior_Icc,mem_prod] at h
  have d := (ha x h.1 y h.2).comp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_add x) (by simp)
  simpa [Function.comp_def,e₁,out,Prod.smul_mk] using d

theorem track₂ {a f : Plane} (ha : ∀ x ∈ Ioo 0 W, ∀ y ∈ Ioo 0 H,
    HasDerivAt (a x) (f x y) y) : Track (rect W H) e₂ (out a) (out f) := by
  rintro ⟨x,y⟩ h
  simp only [rect, interior_prod_eq,interior_Icc,mem_prod] at h
  have d := (ha x h.1 y h.2).comp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_add y) (by simp)
  simpa [Function.comp_def,e₂,out,Prod.smul_mk] using d

/-- The actual field is (a+r,b+s). Only a,b are differentiated. -/
structure Current (W H C : ℝ) where
  a : Plane
  b : Plane
  f : Plane
  g : Plane
  r : Plane
  s : Plane
  ca : Reg a
  cb : Reg b
  cf : Reg f
  cg : Reg g
  cr : Reg r
  cs : Reg s
  da : ∀ x y, Inside W x → Inside H y → HasDerivAt (fun t => a t y) (f x y) x
  db : ∀ x y, Inside W x → Inside H y → HasDerivAt (b x) (g x y) y
  bd : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 H, |a x y + r x y| ≤ C ∧ |b x y + s x y| ≤ C

namespace Current
variable (F : Current W H C)
def X : Fn := out F.a + out F.r
def Y : Fn := out F.b + out F.s
def err : ℝ := area W H (fun x y => |F.r x y|) + area W H (fun x y => |F.s x y|)
def div : ℝ := area W H (fun x y => |F.f x y + F.g x y|)
def price : ℝ := F.err + H * F.div

theorem cx : Continuous F.X := Continuous.add F.ca F.cr
theorem cy : Continuous F.Y := Continuous.add F.cb F.cs
theorem dx : Track (rect W H) e₁ (F.X - out F.r) (out F.f) := by
  rw [X,add_sub_cancel_right]
  exact track₁ fun x hx y hy => F.da x y ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
theorem dy : Track (rect W H) e₂ (F.Y - out F.s) (out F.g) := by
  rw [Y,add_sub_cancel_right]
  exact track₂ fun x hx y hy => F.db x y ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩

structure Potential where
  A : Fn
  B : Fn
  dx : Fn
  dy : Fn
  S : Set Pt
  base : B 0 = 0
  lip : Lip (2 * (C+1)) B
  ca : Continuous A
  cdx : Continuous dx
  cdy : Continuous dy
  tx : Track (rect W H) e₁ A dx
  ty : Track (rect W H) e₂ A dy
  agree : EqOn B A S
  meas : MeasurableSet S
  cost : volume.real (rect W H \ S) ≤ 2 * F.price
  defect : (∫ z in rect W H, (|-F.Y z - dx z| + |F.X z - dy z|)) ≤ F.price


theorem raw_cost (hh : 0 ≤ H) :
    (∫ z in rect W H,
      (|-F.Y z - (V (fun s t => F.f s t + F.g s t) z.1 z.2 - F.b z.1 z.2)| +
        |F.X z - F.a z.1 z.2|)) ≤ F.price := by
  let m : Plane := fun x y => F.f x y + F.g x y
  have cm : Reg m := F.cf.add F.cg
  have cg : Reg (bill m (fun x y => |F.s x y|)) := cm.abs.v.add F.cs.abs
  let dx : Fn := out (V m) - out F.b
  have cx : Continuous dx := Continuous.sub cm.v F.cb
  have cf : Continuous fun z => |-F.Y z - dx z| + |F.X z - F.a z.1 z.2| :=
    (F.cy.neg.sub cx).abs.add (F.cx.sub (show Continuous (out F.a) from F.ca)).abs
  have cp : IsCompact (rect W H) := isCompact_Icc.prod isCompact_Icc
  have e : area W H (fun x y => bill m (fun u v => |F.s u v|) x y + |F.r x y|) ≤
      F.price := by
    rw [cg.area_add F.cr.abs]
    have z := cm.bill_area (W := W) hh F.cs.abs
    unfold price err div
    dsimp only [m] at z
    linarith
  refine le_trans (setIntegral_mono_on (cf.continuousOn.integrableOn_compact cp)
    ((Continuous.continuousOn (cg.add F.cr.abs)).integrableOn_compact cp) cp.measurableSet ?_) e
  intro z hz
  have u : |V m z.1 z.2| ≤ V (fun x y => |m x y|) z.1 z.2 :=
    intervalIntegral.abs_integral_le_integral_abs hz.2.1
  have l := abs_add_le (V m z.1 z.2) (F.s z.1 z.2)
  change |-(F.b z.1 z.2 + F.s z.1 z.2) - (V m z.1 z.2 - F.b z.1 z.2)| +
    |(F.a z.1 z.2 + F.r z.1 z.2) - F.a z.1 z.2| ≤
      V (fun x y => |m x y|) z.1 z.2 + |F.s z.1 z.2| + |F.r z.1 z.2|
  rw [show -(F.b z.1 z.2 + F.s z.1 z.2) - (V m z.1 z.2 - F.b z.1 z.2) =
      -(V m z.1 z.2 + F.s z.1 z.2) by ring,abs_neg,add_sub_cancel_left]
  linarith

theorem potential (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C) : Nonempty F.Potential := by
  obtain ⟨A,S,B,ca,ms,_,lb,eq,der,area⟩ := smoothTruncate hw hh hc
    F.ca F.cb F.cf F.cg F.cr F.cs F.da F.db F.bd
  let d := B 0
  let dx : Plane := fun x y => V (fun s t => F.f s t + F.g s t) x y - F.b x y
  have cx : Reg dx := (F.cf.add F.cg).v.sub F.cb
  refine ⟨⟨fun z => out A z-d,fun z => B z-d,out dx,out F.a,S,
    sub_self _,?_,Continuous.sub ca continuous_const,cx,F.ca,?_,?_,?_,ms,area,F.raw_cost hh⟩⟩
  · intro z t
    rw [sub_sub_sub_cancel_right]
    have h := lb.norm_sub_le z t
    rw [Real.norm_eq_abs] at h
    exact h
  · exact track₁ (a := fun x y => A x y-d)
      fun _ hx _ hy => (der _ hx _ hy).1.sub_const d
  · exact track₂ (a := fun x y => A x y-d)
      fun _ hx _ hy => (der _ hx _ hy).2.sub_const d
  · intro z hz
    exact congrArg (fun t => t - d) (eq hz)
end Current

variable {Q : Set Pt} {F F' : Current W H C}
variable {w : Fn}

theorem crop {f : Fn} (cf : Continuous f) (nf : ∀ z, 0 ≤ f z)
    (sub : Q ⊆ rect W H) :
    (∫ z in Q, f z) ≤ ∫ z in rect W H, f z :=
  integral_mono_measure (Measure.restrict_mono sub le_rfl)
    (Filter.Eventually.of_forall nf)
    (cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

namespace Current
variable (G : Current W H C)

theorem div_crop (sub : Q ⊆ rect W H) :
    (∫ z in Q, |out G.f z + out G.g z|) ≤ G.div :=
  crop (Continuous.add G.cf G.cg).abs (fun _ => abs_nonneg _) sub

theorem err_crop (sub : Q ⊆ rect W H) :
    (∫ z in Q, amounts (out G.r) (out G.s) z) ≤ G.err := by
  unfold err
  rw [← G.cr.abs.area_add G.cs.abs]
  exact crop (G.cr.abs.add G.cs.abs) (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) sub

namespace Potential
variable (p : F.Potential) (q : F'.Potential)

theorem cost_pair : volume.real (rect W H \ (p.S ∩ q.S)) ≤ 2 * (F.price + F'.price) := by
  have eq : rect W H \ (p.S ∩ q.S) = (rect W H \ p.S) ∪ (rect W H \ q.S) := by
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_union]
    tauto
  rw [eq,mul_add]
  exact (measureReal_union_le _ _).trans (add_le_add p.cost q.cost)

theorem lip_pair (C' : ℝ) (hc : 4 * (C+1) ≤ C') : Lip C' (p.B-q.B) := by
  intro z t
  simp only [Pi.sub_apply]
  rw [show p.B z - q.B z - (p.B t - q.B t) =
      p.B z - p.B t - (q.B z - q.B t) by ring]
  refine (abs_sub _ _).trans ((add_le_add (p.lip z t) (q.lip z t)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem defect_pair (cq : IsCompact Q) (sub : Q ⊆ rect W H) :
    (∫ z in Q, (|(-F.Y z - -F'.Y z) - (p.dx z - q.dx z)| +
      |(F.X z - F'.X z) - (p.dy z - q.dy z)|)) ≤ F.price + F'.price := by
  let E (J : Current W H C) (P : J.Potential) : Fn :=
    fun z => |-J.Y z - P.dx z| + |J.X z - P.dy z|
  have ec (J : Current W H C) (P : J.Potential) : Continuous (E J P) :=
    (J.cy.neg.sub P.cdx).abs.add (J.cx.sub P.cdy).abs
  have le (J : Current W H C) (P : J.Potential) : (∫ z in Q, E J P z) ≤ J.price :=
    (crop (ec J P) (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) sub).trans P.defect
  have lc : Continuous (fun z => |(-F.Y z - -F'.Y z) - (p.dx z - q.dx z)| +
      |(F.X z - F'.X z) - (p.dy z - q.dy z)|) :=
    ((F.cy.neg.sub F'.cy.neg).sub (p.cdx.sub q.cdx)).abs.add
      ((F.cx.sub F'.cx).sub (p.cdy.sub q.cdy)).abs
  have rc : Continuous (fun z => E F p z + E F' q z) := (ec F p).add (ec F' q)
  refine le_trans ?_ (add_le_add (le F p) (le F' q))
  rw [← integral_add ((ec F p).continuousOn.integrableOn_compact cq)
    ((ec F' q).continuousOn.integrableOn_compact cq)]
  apply setIntegral_mono (lc.continuousOn.integrableOn_compact cq)
    (rc.continuousOn.integrableOn_compact cq)
  intro z
  have u (a b c d : ℝ) : |(a-b) - (c-d)| ≤ |a-c| + |b-d| := by
    rw [show a - b - (c - d) = a - c - (b - d) by ring]
    exact abs_sub _ _
  simp only [E]
  linarith only [u (-F.Y z) (-F'.Y z) (p.dx z) (q.dx z),
    u (F.X z) (F'.X z) (p.dy z) (q.dy z)]
end Potential
end Current

def pairing (Q : Set Pt) (w : Fn) (F G : Current W H C) :=
  ∫ z in Q, wedge w (-F.Y) F.X G.X G.Y z

theorem pairing_sub (F F' G : Current W H C) (cq : IsCompact Q) (cw : Continuous w) :
    pairing Q w F G - pairing Q w F' G =
      ∫ z in Q, wedge w ((-F.Y)-(-F'.Y)) (F.X-F'.X) G.X G.Y z := by
  have c (J : Current W H C) : Continuous (wedge w (-J.Y) J.X G.X G.Y) :=
    cw.mul ((J.cy.neg.mul G.cx).add (J.cx.mul G.cy))
  unfold pairing
  rw [← integral_sub ((c F).continuousOn.integrableOn_compact cq)
    ((c F').continuousOn.integrableOn_compact cq)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [wedge,Pi.sub_apply,Pi.neg_apply]
    ring

/-- The pair estimate used with F=Fⱼ, F'=Fₖ and G=Gⱼ. No individual
L¹ derivative bound is present on the right. -/
theorem transfer (G : Current W H C) (p : F.Potential) (q : F'.Potential)
    {L D : ℝ} (hc : 0 ≤ C) (hl : 4 * (C+1) ≤ L) (hd : 0 ≤ D)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (closed : tsupport w ⊆ interior Q) (lw : Lip L w) (bw : ∀ z ∈ Q, |w z| ≤ L)
    (small : ∀ z ∈ rect W H, |p.B z - q.B z| ≤ D) :
    |pairing Q w F G - pairing Q w F' G| ≤
      L*L * ((F.price + F'.price + 4 * (2 * (F.price + F'.price)) * (L+L)) + G.err) +
      L*D * (G.div + (volume.real Q * (2*L) + G.err)) := by
  have h : 0 ≤ L := by linarith
  have t : Q ⊆ rect W H := sub.trans interior_subset
  have bds (J : Current W H C) (z : Pt) (hz : z ∈ Q) :
      |J.X z| ≤ C ∧ |J.Y z| ≤ C :=
    J.bd z.1 (t hz).1 z.2 (t hz).2
  have bd (z : Pt) (hz : z ∈ Q) :
      |(-F.Y - -F'.Y) z| ≤ L ∧ |(F.X - F'.X) z| ≤ L ∧
      |w z| ≤ L ∧ |G.X z| ≤ L ∧ |G.Y z| ≤ L := by
    obtain ⟨a,b⟩ := bds F z hz
    obtain ⟨a',b'⟩ := bds F' z hz
    obtain ⟨u,v⟩ := bds G z hz
    refine ⟨?_,?_,bw z hz,u.trans (by linarith),v.trans (by linarith)⟩
    · simp only [Pi.sub_apply,Pi.neg_apply]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg,abs_neg]
      linarith
    · exact (abs_sub _ _).trans (by linarith)
  have tx : Track (rect W H) e₁ (p.A-q.A) (p.dx-q.dx) :=
    fun z hz => (p.tx _ hz).sub (q.tx _ hz)
  have ty : Track (rect W H) e₂ (p.A-q.A) (p.dy-q.dy) :=
    fun z hz => (p.ty _ hz).sub (q.ty _ hz)
  have eq : EqOn (p.B-q.B) (p.A-q.A) (p.S ∩ q.S) :=
    fun _ hz => congrArg₂ (· - ·) (p.agree hz.1) (q.agree hz.2)
  rw [pairing_sub _ _ _ cq (lw.cont h)]
  refine (local_compare (D := D) cq (isCompact_Icc.prod isCompact_Icc)
    (p.meas.inter q.meas) sub closed norm₁ norm₂
    (F.cy.neg.sub F'.cy.neg) (F.cx.sub F'.cx) (p.ca.sub q.ca)
    G.cx G.cy G.cr G.cs (p.cdx.sub q.cdx) (p.cdy.sub q.cdy)
    G.cf G.cg tx ty G.dx G.dy h lw (p.lip_pair q L hl) eq bd small).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (p.defect_pair q cq t)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.cost_pair q)
        (by norm_num)) (add_nonneg h h))) (G.err_crop t)) (mul_self_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (G.div_crop t) (add_le_add_right (G.err_crop t) _))
      (mul_nonneg h hd))
end
end Rect101.Shift
