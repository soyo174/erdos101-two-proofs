import RectCargo101

/-! Smoothing a bounded two-component density admitting an approximation
by a pair of measure currents. Both local distributional bounds are tested
only on nonnegative C¹ functions. The two dominating measures need not
have densities, and the carriers of the approximating currents are arbitrary. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

structure LocalTest (Ω : Set Pt) (u : Fn) : Prop where
  reg : ContDiff ℝ 1 u
  pos : ∀ t, 0 ≤ u t
  cp : HasCompactSupport u
  supp : tsupport u ⊆ Ω

def charges (X : Fn) (A : Cargo) (u : Fn) :=
  (∫ t, u t * X t) - A.test u

structure Rough (Ω : Set Pt) (C : ℝ) where
  X : Fn
  Y : Fn
  ix : Integrable X
  iy : Integrable Y
  bx : ∀ᵐ z ∂volume, |X z| ≤ C
  byy : ∀ᵐ z ∂volume, |Y z| ≤ C
  A : Cargo
  B : Cargo
  ν : Measure Pt
  μ : Measure Pt
  fν : IsFiniteMeasure ν
  fμ : IsFiniteMeasure μ
  cover : ∀ u, LocalTest Ω u →
    |charges X A u| + |charges Y B u| ≤ ∫ t, u t ∂ν
  source : ∀ u, LocalTest Ω u →
    |A.test (Cargo.partialD u e₁) + B.test (Cargo.partialD u e₂)| ≤ ∫ t, u t ∂μ

attribute [instance] Rough.fν Rough.fμ

variable {Ω : Set Pt} {C W H : ℝ} (F : Rough Ω C)

def Rough.blur (σ : Bump) (W H : ℝ) : Current W H C where
  a := Function.curry (F.A.smear (kernel σ))
  b := Function.curry (F.B.smear (kernel σ))
  f := Function.curry (F.A.smear (Cargo.partialD (kernel σ) e₁))
  g := Function.curry (F.B.smear (Cargo.partialD (kernel σ) e₂))
  r := Function.curry (smoothFn σ F.X - F.A.smear (kernel σ))
  s := Function.curry (smoothFn σ F.Y - F.B.smear (kernel σ))
  ca := by
    obtain ⟨_,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
    exact F.A.smooth (kreg σ).continuous b
  cb := by
    obtain ⟨_,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
    exact F.B.smooth (kreg σ).continuous b
  cf := F.A.smooth' (kreg σ) (kcp σ) e₁
  cg := F.B.smooth' (kreg σ) (kcp σ) e₂
  cr := by
    obtain ⟨_,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
    exact (smooth_cont F.ix σ).sub (F.A.smooth (kreg σ).continuous b)
  cs := by
    obtain ⟨_,b⟩ := (kcp σ).exists_bound_of_continuous (kreg σ).continuous
    exact (smooth_cont F.iy σ).sub (F.B.smooth (kreg σ).continuous b)
  da x y _ _ := F.A.derivative (kreg σ) (kcp σ) (γ := fun t => (t,y))
    (e := e₁) (fun t => (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y).hasDerivAt) x
  db x y _ _ := F.B.derivative (kreg σ) (kcp σ) (γ := fun t => (x,t))
    (e := e₂) (fun t => (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasDerivAt) y
  bd x _ y _ := by
    simp only [Function.curry_apply,Pi.sub_apply,add_sub_cancel]
    exact ⟨smooth_bound F.ix F.bx σ _,smooth_bound F.iy F.byy σ _⟩

theorem Rough.blur_x (σ : Bump) : (F.blur σ W H).X = smoothFn σ F.X := by
  funext ⟨x,y⟩
  simp only [Current.X,out,blur,Function.uncurry_apply_pair,Function.curry_apply,Pi.add_apply,
    Pi.sub_apply, add_sub_cancel]

theorem Rough.blur_y (σ : Bump) : (F.blur σ W H).Y = smoothFn σ F.Y := by
  funext ⟨x,y⟩
  simp only [Current.Y,out,blur,Function.uncurry_apply_pair,Function.curry_apply,Pi.add_apply,
    Pi.sub_apply, add_sub_cancel]

def Fits (R Ω : Set Pt) (σ : Bump) := Metric.cthickening σ.rOut R ⊆ Ω
theorem Fits.local_test {R : Set Pt} {σ : Bump} (f : Fits R Ω σ) {z : Pt}
    (hz : z ∈ R) : LocalTest Ω (checkAt σ z) :=
  ⟨test_reg σ z,kpos σ z,(isCompact_closedBall z σ.rOut).of_isClosed_subset
    (isClosed_tsupport _) (test_support σ z),
    (test_support σ z).trans ((Metric.closedBall_subset_cthickening hz _).trans f)⟩

theorem Rough.blur_source {σ : Bump} (f : Fits (rect W H) Ω σ) :
    (F.blur σ W H).div ≤ F.μ.real univ := by
  let G := F.blur σ W H
  change (∫ z in rect W H, |out G.f z + out G.g z|) ≤ _
  refine smear_cost (isCompact_Icc.prod isCompact_Icc) σ (Continuous.add G.cf G.cg) ?_
  intro z hz
  have p := F.source _ (f.local_test hz)
  rw [test_deriv,test_deriv,Cargo.test_neg,Cargo.test_neg,← neg_add,abs_neg] at p
  exact p

theorem Rough.blur_err {σ : Bump} (f : Fits (rect W H) Ω σ) :
    (F.blur σ W H).err ≤ F.ν.real univ := by
  let G := F.blur σ W H
  have cp : IsCompact (rect W H) := isCompact_Icc.prod isCompact_Icc
  have cr : Continuous (out G.r) := G.cr
  have cs : Continuous (out G.s) := G.cs
  change (∫ z in rect W H, |out G.r z|) + (∫ z in rect W H, |out G.s z|) ≤ _
  rw [← integral_add (cr.abs.continuousOn.integrableOn_compact cp)
    (cs.abs.continuousOn.integrableOn_compact cp)]
  have d := (fun z hz => F.cover _ (f.local_test (z := z) hz))
  have b : ∀ z ∈ rect W H, |out G.r z| + |out G.s z| ≤ ∫ t, checkAt σ z t ∂F.ν := d
  have u := smear_cost cp σ (μ := F.ν) (cr.abs.add cs.abs)
    (fun z hz => by rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]; exact b z hz)
  have p (x y : ℝ) : |(|x| + |y|)| = |x| + |y| :=
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  simp only [Pi.add_apply,p] at u
  exact u

end
end Rect101.Shift
