import RectPanel101

/-! A tail-net proof of the weak determinant limit. A finite net of actual
potentials in an arbitrarily remote tail replaces subsequence extraction.
No derivative of a limiting potential or of any Lipschitz potential. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

theorem net {R : Set Pt} {L : ℝ} {B : ℕ → Fn}
    (cr : IsCompact R) (hL : 0 < L)
    (lip : ∀ j, Lip L (B j)) (base : ∀ j, B j 0 = 0)
    (N : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ S : Set ℕ, S.Finite ∧ S ⊆ Ici N ∧
      ∀ j ≥ N, ∃ k ∈ S, ∀ z ∈ R, |B j z - B k z| ≤ δ := by
  classical
  have ep : 0 < δ/3 := by linarith
  have rad := div_pos ep hL
  obtain ⟨T,tR,tf,cover⟩ := Metric.finite_approx_of_totallyBounded cr.totallyBounded _ rad
  let := tf.fintype
  let e : ℕ → T → ℝ := fun j t => B j t.val
  have tb : TotallyBounded (e '' Ici N) := by
    let J := fun t : T => Icc (-(L * ‖t.val‖)) (L * ‖t.val‖)
    have cp : IsCompact (univ.pi J) := isCompact_univ_pi fun _ => isCompact_Icc
    refine cp.totallyBounded.subset ?_
    rintro _ ⟨j,_,rfl⟩ t _
    have u := lip j t.val 0
    rw [base,sub_zero,sub_zero] at u
    exact abs_le.mp u
  obtain ⟨V,vs,vf,balls⟩ := Metric.finite_approx_of_totallyBounded tb _ ep
  have choose (x : V) : ∃ k ≥ N, e k = x.val := vs x.property
  choose k hk ek using choose
  let := vf.fintype
  refine ⟨range k, finite_range k, ?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact hk a
  intro j hj
  obtain ⟨x,hx,hjx⟩ := mem_iUnion₂.mp (balls (show e j ∈ e '' Ici N from ⟨j,hj,rfl⟩))
  let a : V := ⟨x,hx⟩
  have close : Dist.dist (e j) (e (k a)) < δ/3 := by
    rw [ek]
    exact hjx
  refine ⟨k a,mem_range_self _,?_⟩
  intro z hz
  obtain ⟨t,ht,near⟩ := mem_iUnion₂.mp (cover hz)
  have r : L * ‖z-t‖ ≤ δ/3 := by
    rw [mul_comm,← le_div_iff₀ hL,← dist_eq_norm]
    exact (Metric.mem_ball.mp near).le
  have y := (dist_le_pi_dist (e j) (e (k a)) ⟨t,ht⟩).trans close.le
  rw [Real.dist_eq] at y
  change |B j t - B (k a) t| ≤ δ/3 at y
  have l₁ := (lip j z t).trans r
  have l₂ := (lip (k a) z t).trans r
  rw [abs_sub_comm] at l₂
  linarith only [abs_sub_le (B j z) (B j t) (B (k a) z),
    abs_sub_le (B j t) (B (k a) t) (B (k a) z),y,l₁,l₂]

theorem diagonal {R : Set Pt} {L : ℝ} {P : ℕ → Fn}
    (cr : IsCompact R) (hL : 0 < L)
    (lip : ∀ j, Lip L (P j)) (base : ∀ j, P j 0 = 0)
    {T : ℕ → ℕ → ℝ} {U A B : ℕ → ℝ} {b ℓ : ℝ}
    (row : ∀ k, Tendsto (T k) atTop (𝓝 (U k)))
    (col : Tendsto U atTop (𝓝 ℓ))
    (a : Tendsto A atTop (𝓝 0)) (d : Tendsto B atTop (𝓝 b))
    (cost : ∀ j k, ∀ D : ℝ, 0 ≤ D → (∀ z ∈ R, |P j z - P k z| ≤ D) →
      |T j j - T k j| ≤ A j + A k + D * B j) :
    Tendsto (fun j => T j j) atTop (𝓝 ℓ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε/6 := by linarith
  have c : 0 < |b| + 1 := by linarith [abs_nonneg b]
  have ea : ∀ᶠ j in atTop, A j < ε/6 := (tendsto_order.mp a).2 _ pos
  have eu := Metric.tendsto_nhds.mp col _ pos
  have eb := (tendsto_order.mp d).2 (|b|+1) (by linarith [le_abs_self b])
  obtain ⟨N,n⟩ := eventually_atTop.mp (ea.and (eu.and eb))
  let δ := (ε/6) / (|b|+1)
  have hd : 0 < δ := div_pos pos c
  obtain ⟨S,fs,sub,cover⟩ := net cr hL lip base N δ hd
  have every : ∀ᶠ j in atTop, ∀ k ∈ S, Dist.dist (T k j) (U k) < ε/6 :=
    fs.eventually_all.mpr fun k _ => Metric.tendsto_nhds.mp (row k) _ pos
  filter_upwards [every,eventually_ge_atTop N] with j hall hj
  obtain ⟨k,hk,small⟩ := cover j hj
  obtain ⟨aj,_,bj⟩ := n j hj
  obtain ⟨ak,ck,_⟩ := n k (sub hk)
  have e := hall k hk
  have p : δ * B j ≤ ε / 6 := by
    have q := mul_le_mul_of_nonneg_left bj.le hd.le
    simpa only [δ,div_mul_cancel₀ _ c.ne'] using q
  have bd := cost j k δ hd.le small
  rw [Real.dist_eq] at e ck ⊢
  linarith only [abs_sub_le (T j j) (T k j) ℓ,abs_sub_le (T k j) (U k) ℓ,
    e,ck,aj,ak,p,bd,pos]

variable {Q : Set Pt} {W H C L : ℝ} {w : Fn}

theorem smooth_limit (F G : ℕ → Current W H C) {U : ℕ → ℝ} {ℓ : ℝ}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C) (hl : 4 * (C+1) ≤ L)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (closed : tsupport w ⊆ interior Q) (lw : Lip L w) (bw : ∀ z ∈ Q, |w z| ≤ L)
    (ef : Tendsto (fun j => (F j).err) atTop (𝓝 0))
    (df : Tendsto (fun j => (F j).div) atTop (𝓝 0))
    (eg : Tendsto (fun j => (G j).err) atTop (𝓝 0))
    (dg : Tendsto (fun j => (G j).div) atTop (𝓝 0))
    (row : ∀ k, Tendsto (fun j => pairing Q w (F k) (G j)) atTop (𝓝 (U k)))
    (col : Tendsto U atTop (𝓝 ℓ)) :
    Tendsto (fun j => pairing Q w (F j) (G j)) atTop (𝓝 ℓ) := by
  let P (j : ℕ) := Classical.choice ((F j).potential hw hh hc)
  let A (j : ℕ) := L*L * ((F j).price + 4 * (2 * (F j).price) * (L+L) + (G j).err)
  let B (j : ℕ) := L*((G j).div + (volume.real Q * (2*L) + (G j).err))
  have dp : Tendsto (fun j => (F j).price) atTop (𝓝 0) := by
    simpa only [Current.price,mul_zero,add_zero] using ef.add (df.const_mul H)
  have ea : Tendsto A atTop (𝓝 0) := by
    have term := (((dp.const_mul 2).const_mul 4).mul_const (L+L))
    simpa only [A,mul_zero,zero_mul,add_zero] using ((dp.add term).add eg).const_mul (L*L)
  have eb : Tendsto B atTop (𝓝 (L * (volume.real Q * (2*L)))) := by
    simpa only [B,add_zero,zero_add] using
      (dg.add (eg.const_add (volume.real Q * (2*L)))).const_mul L
  have pos : 0 < 2 * (C+1) := by linarith
  refine diagonal (R := rect W H) (P := fun j => (P j).B)
    (isCompact_Icc.prod isCompact_Icc) pos (fun j => (P j).lip) (fun j => (P j).base)
    (T := fun k j => pairing Q w (F k) (G j)) row col ea eb ?_
  intro j k D hd near
  refine (transfer (G j) (P j) (P k) hc hl hd cq sub closed lw bw near).trans ?_
  have nonneg : 0 ≤ (G k).err := by
    unfold Current.err area
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _)
  unfold A B
  linarith only [mul_nonneg (mul_self_nonneg L) nonneg]

/-- Weak-star testing on a fixed compact subrectangle. -/
def Weak (Q : Set Pt) (F : ℕ → Current W H C) (f g : Fn) :=
  ∀ r s : Fn, IntegrableOn r Q → IntegrableOn s Q →
    Tendsto (fun j => ∫ z in Q, (r z * (F j).X z + s z * (F j).Y z)) atTop
      (𝓝 (∫ z in Q, (r z * f z + s z * g z)))

def detTest (Q : Set Pt) (w a b c d : Fn) :=
  ∫ z in Q, w z * (a z * d z - b z * c z)

theorem left_test (Q : Set Pt) (w a b c d : Fn) :
    (∫ z in Q, ((w z * d z) * a z + (w z * -c z) * b z)) =
      detTest Q w a b c d := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by ring

theorem right_test (Q : Set Pt) (w a b c d : Fn) :
    (∫ z in Q, ((w z * -b z) * c z + (w z * a z) * d z)) =
      detTest Q w a b c d := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by ring

theorem pairing_test (Q : Set Pt) (w : Fn) (F G : Current W H C) :
    pairing Q w F G = detTest Q w F.X F.Y G.X G.Y := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp only [wedge,Pi.neg_apply]; ring

/-- Local determinant lemma for corrected smooth currents.
The errors tending to zero are the L¹ vector correction and the L¹
divergence of the *corrected* field (with cancellation). No uniform bounds
on individual derivatives, boundary flux or a potential are assumed. -/
theorem div_curl (F G : ℕ → Current W H C) {a b c d : Fn}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C) (hl : 4 * (C+1) ≤ L)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (closed : tsupport w ⊆ interior Q) (lw : Lip L w) (bw : ∀ z ∈ Q, |w z| ≤ L)
    (ef : Tendsto (fun j => (F j).err) atTop (𝓝 0))
    (df : Tendsto (fun j => (F j).div) atTop (𝓝 0))
    (eg : Tendsto (fun j => (G j).err) atTop (𝓝 0))
    (dg : Tendsto (fun j => (G j).div) atTop (𝓝 0))
    (wf : Weak Q F a b) (wg : Weak Q G c d)
    (ic : IntegrableOn c Q) (id' : IntegrableOn d Q) :
    Tendsto (fun j => detTest Q w (F j).X (F j).Y (G j).X (G j).Y) atTop
      (𝓝 (detTest Q w a b c d)) := by
  have cw := lw.cont (by linarith)
  have row (k : ℕ) : Tendsto (fun j => pairing Q w (F k) (G j)) atTop
      (𝓝 (detTest Q w (F k).X (F k).Y c d)) := by
    have e := wg (fun z => w z * -(F k).Y z) (fun z => w z * (F k).X z)
      ((cw.mul (F k).cy.neg).continuousOn.integrableOn_compact cq)
      ((cw.mul (F k).cx).continuousOn.integrableOn_compact cq)
    simp only [right_test] at e
    simpa only [pairing_test] using e
  have col : Tendsto (fun k => detTest Q w (F k).X (F k).Y c d) atTop
      (𝓝 (detTest Q w a b c d)) := by
    have e := wf (fun z => w z * d z) (fun z => w z * -c z)
      (IntegrableOn.continuousOn_mul cw.continuousOn id' cq)
      (IntegrableOn.continuousOn_mul cw.continuousOn ic.neg cq)
    simpa only [Pi.neg_apply,left_test] using e
  simpa only [pairing_test] using
    smooth_limit F G hw hh hc hl cq sub closed lw bw ef df eg dg row col

end
end Rect101.Shift
