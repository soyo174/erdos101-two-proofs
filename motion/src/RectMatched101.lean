import RectDiag101

/-! Transfer weak limits and products back to the original bounded densities. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

structure Matched (Q : Set Pt) (C : ℝ) (F G : ℕ → Fn) : Prop where
  im : ∀ n, IntegrableOn (F n) Q
  jm : ∀ n, IntegrableOn (G n) Q
  ib : ∀ n, ∀ᵐ z ∂volume.restrict Q, |F n z| ≤ C
  jb : ∀ n, ∀ᵐ z ∂volume.restrict Q, |G n z| ≤ C
  eq : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun n => F n z - G n z) atTop (𝓝 0)

namespace Matched

variable {Q : Set Pt} {C D : ℝ} {F G H K : ℕ → Fn}

theorem wtest (m : Matched Q C F G) {w : Fn} (iw : IntegrableOn w Q) :
    Tendsto (fun j => (∫ z in Q, w z * F j z) - (∫ z in Q, w z * G j z)) atTop (𝓝 0) := by
  let Y (j : ℕ) (z : Pt) := w z * F j z - w z * G j z
  have i (j : ℕ) := (iw.mul_bdd (m.im j).aestronglyMeasurable (m.ib j))
  have k (j : ℕ) := (iw.mul_bdd (m.jm j).aestronglyMeasurable (m.jb j))
  have b (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, ‖Y j z‖ ≤ |w z| * (C+C) := by
    filter_upwards [m.ib j,m.jb j] with z a d
    dsimp only [Y]
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add a d)) (abs_nonneg _)
  have a : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => Y j z) atTop (𝓝 0) := by
    filter_upwards [m.eq] with z e
    simpa only [Y,mul_sub,mul_zero] using e.const_mul (w z)
  have u := tendsto_integral_of_dominated_convergence (F := Y) (f := fun _ => (0:ℝ))
    _ (fun j => ((i j).sub (k j)).aestronglyMeasurable)
    (iw.abs.mul_const (C+C)) b a
  simpa only [Y,integral_sub (i _) (k _),integral_zero] using u

theorem mul (m : Matched Q C F G) (p : Matched Q D H K) :
    Matched Q (C*D) (fun j => F j * H j) (fun j => G j * K j) where
  im j := (m.im j).mul_bdd (p.im j).aestronglyMeasurable (p.ib j)
  jm j := (m.jm j).mul_bdd (p.jm j).aestronglyMeasurable (p.jb j)
  ib j := by
    filter_upwards [m.ib j,p.ib j] with z a b
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  jb j := by
    filter_upwards [m.jb j,p.jb j] with z a b
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  eq := by
    filter_upwards [m.eq,p.eq,ae_all_iff.mpr m.jb,ae_all_iff.mpr p.ib] with z a b c d
    have e := (a.abs.mul_const D).add (b.abs.const_mul C)
    simp only [abs_zero,zero_mul,mul_zero,add_zero] at e
    refine squeeze_zero_norm (fun j => ?_) e
    simp only [Real.norm_eq_abs,Pi.mul_apply]
    rw [show F j z * H j z - G j z * K j z =
      (F j z-G j z) * H j z + G j z * (H j z-K j z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (d j) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (c j) (abs_nonneg _))

theorem sub (m : Matched Q C F G) (p : Matched Q D H K) :
    Matched Q (C+D) (fun j => F j - H j) (fun j => G j - K j) where
  im j := (m.im j).sub (p.im j)
  jm j := (m.jm j).sub (p.jm j)
  ib j := by
    filter_upwards [m.ib j,p.ib j] with z a b
    exact (abs_sub _ _).trans (add_le_add a b)
  jb j := by
    filter_upwards [m.jb j,p.jb j] with z a b
    exact (abs_sub _ _).trans (add_le_add a b)
  eq := by
    filter_upwards [m.eq,p.eq] with z a b
    have h := a.sub b
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    simp only [Pi.sub_apply]; ring

end Matched

variable {Q Ω : Set Pt} {W H C L : ℝ}
variable {F G : ℕ → Rough Ω C} {U V : ℕ → Current W H C}

theorem Approx.first (m : Approx Q F U) (cp : IsCompact Q) (sub : Q ⊆ rect W H) :
    Matched Q C (fun j => (U j).X) (fun j => (F j).X) where
  im j := (U j).cx.continuousOn.integrableOn_compact cp
  jm j := (F j).ix.integrableOn
  ib j := by
    filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
    exact ((U j).bd _ (sub hz).1 _ (sub hz).2).1
  jb j := ae_restrict_of_ae (F j).bx
  eq := m.x

theorem Approx.second (m : Approx Q F U) (cp : IsCompact Q) (sub : Q ⊆ rect W H) :
    Matched Q C (fun j => (U j).Y) (fun j => (F j).Y) where
  im j := (U j).cy.continuousOn.integrableOn_compact cp
  jm j := (F j).iy.integrableOn
  ib j := by
    filter_upwards [ae_restrict_mem cp.measurableSet] with z hz
    exact ((U j).bd _ (sub hz).1 _ (sub hz).2).2
  jb j := ae_restrict_of_ae (F j).byy
  eq := m.y

def ScalarWeak (Q : Set Pt) (F : ℕ → Fn) (a : Fn) :=
  ∀ w : Fn, IntegrableOn w Q →
    Tendsto (fun j => ∫ z in Q, w z * F j z) atTop (𝓝 (∫ z in Q, w z * a z))

structure WeakPair (Q : Set Pt) (F : ℕ → Rough Ω C) (a b : Fn) : Prop where
  x : ScalarWeak Q (fun j => (F j).X) a
  y : ScalarWeak Q (fun j => (F j).Y) b
  ma : AEStronglyMeasurable a (volume.restrict Q)
  mb : AEStronglyMeasurable b (volume.restrict Q)
  ba : ∀ᵐ z ∂volume.restrict Q, |a z| ≤ C
  bb : ∀ᵐ z ∂volume.restrict Q, |b z| ≤ C

theorem Approx.weak {a b : Fn} (m : Approx Q F U) (cp : IsCompact Q)
    (sub : Q ⊆ rect W H) (wf : WeakPair Q F a b) : Weak Q U a b := by
  intro r s ir is'
  have x := m.first cp sub
  have y := m.second cp sub
  have d := ((x.wtest ir).add (wf.x r ir)).add ((y.wtest is').add (wf.y s is'))
  simp only [zero_add,sub_add_cancel] at d
  rw [integral_add (ir.mul_bdd wf.ma wf.ba) (is'.mul_bdd wf.mb wf.bb)]
  refine d.congr' (Eventually.of_forall fun j => ?_)
  exact (integral_add (ir.mul_bdd (x.im j).aestronglyMeasurable (x.ib j))
    (is'.mul_bdd (y.im j).aestronglyMeasurable (y.ib j))).symm

structure Vanish (F : ℕ → Rough Ω C) : Prop where
  err : Tendsto (fun j => (F j).ν.real univ) atTop (𝓝 0)
  div : Tendsto (fun j => (F j).μ.real univ) atTop (𝓝 0)

theorem Approx.est (m : Approx Q F U) (v : Vanish F) :
    Tendsto (fun j => (U j).err) atTop (𝓝 0) ∧
    Tendsto (fun j => (U j).div) atTop (𝓝 0) := by
  constructor
  · exact squeeze_zero (fun j => add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _)) m.err v.err
  · exact squeeze_zero (fun j => integral_nonneg fun _ => abs_nonneg _) m.div v.div

/-- The determinant lemma before smoothing. The densities in the conclusion
are the original ones. The measures controlling the distributional inequalities
need only have small total masses, without absolute continuity or Lᵖ bounds. -/
theorem rough_div_curl {w a b c d : Fn}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C) (hl : 4 * (C+1) ≤ L)
    (op : IsOpen Ω) (inside : rect W H ⊆ Ω)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (closed : tsupport w ⊆ interior Q) (lw : Lip L w) (bw : ∀ z ∈ Q, |w z| ≤ L)
    (ef : Vanish F) (eg : Vanish G) (wf : WeakPair Q F a b) (wg : WeakPair Q G c d) :
    Tendsto (fun j => detTest Q w (F j).X (F j).Y (G j).X (G j).Y) atTop
      (𝓝 (detTest Q w a b c d)) := by
  have sr := sub.trans interior_subset
  obtain ⟨U,u⟩ := approximate F cq op inside
  obtain ⟨V,v⟩ := approximate G cq op inside
  obtain ⟨eu,du⟩ := u.est ef
  obtain ⟨ev,dv⟩ := v.est eg
  have iw : IntegrableOn w Q := (lw.cont (by linarith)).continuousOn.integrableOn_compact cq
  have ic : IntegrableOn (fun _ => C) Q := integrableOn_const cq.measure_lt_top.ne
  have l := div_curl U V hw hh hc hl cq sub closed lw bw eu du ev dv
    (u.weak cq sr wf) (v.weak cq sr wg)
    (ic.mono' wg.ma wg.ba) (ic.mono' wg.mb wg.bb)
  have h := (((u.first cq sr).mul (v.second cq sr)).sub
    ((u.second cq sr).mul (v.first cq sr))).wtest iw
  have k := l.sub h
  simp only [detTest,Pi.sub_apply,Pi.mul_apply,sub_sub_cancel,sub_zero] at k
  exact k

end
end Rect101.Shift
