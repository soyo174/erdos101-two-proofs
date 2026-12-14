import EscapeProbe101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

variable {Ω Q : Set Pt} {C : ℝ} {σ : Bump} {z : Pt}

theorem valid (hz : closedBall z σ.rOut ⊆ Q) (h : Q ⊆ Ω) : LocalTest Ω (checkAt σ z) :=
  ⟨test_reg σ z,kpos σ z,(isCompact_closedBall z σ.rOut).of_isClosed_subset
    (isClosed_tsupport _) (test_support σ z),(test_support σ z).trans (hz.trans h)⟩

theorem guard (hz : z ∈ Core Q σ) (e t : Pt) (ht : t ∉ Q) : grad σ e z t = 0 := by
  have hc : closedBall z σ.rOut ⊆ Q := interior_subset hz
  have out : t ∉ tsupport (checkAt σ z) := fun a => ht (hc (test_support σ z a))
  have h0 : Cargo.partialD (checkAt σ z) e t = 0 := by
    rw [Cargo.partialD,fderiv_of_notMem_tsupport ℝ out]
    rfl
  rw [test_deriv,Pi.neg_apply,neg_eq_zero] at h0
  exact h0

theorem local_pass (hz : z ∈ Core Q σ) (h : Q ⊆ Ω) (e : Pt) (A : Cargo)
    {g : Fn} (hi : Integrable g)
    (test : ∀ u, LocalTest Ω u → (∫ t, u t * g t) = A.test u) :
    (∫ t in Q, grad σ e z t * g t) = A.test (grad σ e z) := by
  let B : Cargo := ⟨Pt,volume,id,g,measurable_id,hi⟩
  have he : B.smear (kernel σ) =ᶠ[𝓝 z] A.smear (kernel σ) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with w hw
    exact test _ (valid (interior_subset hw) h)
  let γ (s : ℝ) := z + s • e
  have φ : ∀ s, HasDerivAt γ e s := line
  have u : Tendsto γ (𝓝 0) (𝓝 z) := by
    simpa only [show γ 0 = z by simp [γ]] using (φ 0).continuousAt.tendsto
  have a := A.derivative (kreg σ) (kcp σ) φ 0
  have b := B.derivative (kreg σ) (kcp σ) φ 0
  have c := b.unique (a.congr_of_eventuallyEq (he.comp_tendsto u))
  rw [show γ 0 = z by simp [γ]] at c
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by rw [guard hz e t ht,zero_mul])]
  exact c

theorem diff_guard (F : Leaf Ω C) (hz : z ∈ Core Q σ) (h : Q ⊆ Ω) (e : Pt)
    {L : ℝ} (d : ∀ t, ‖grad σ e z t‖ ≤ L)
    {g : Fn} {p v : F.s.ι × ℝ → ℝ}
    (ig : Integrable g) (ip : Integrable p F.s.law) (iv : Integrable v F.s.law)
    (err : ∀ t, |p t - v t| ≤ F.gap t)
    (test : ∀ u, LocalTest Ω u → (∫ t, u t * g t) = ∫ i, u (F.s.foot i) * p i ∂F.s.law) :
    |(∫ t in Q, grad σ e z t * g t) - (∫ i, grad σ e z (F.s.foot i) * v i ∂F.s.law)| ≤
      L * F.loss := by
  let A : Cargo := ⟨F.s.ι × ℝ,F.s.law,F.s.foot,p,F.s.mγ,ip⟩
  have mult {a : F.s.ι × ℝ → ℝ} (j : Integrable a F.s.law) :
      Integrable (fun i => grad σ e z (F.s.foot i) * a i) F.s.law :=
    j.bdd_mul ((grad_bd σ e z).1.comp F.s.mγ).aestronglyMeasurable
      (Eventually.of_forall fun _ => d _)
  rw [local_pass hz h e A ig test]
  change |(∫ i, grad σ e z (F.s.foot i) * p i ∂F.s.law) - _| ≤ _
  rw [← integral_sub (mult ip) (mult iv)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := F.s.foot ⁻¹' Ω) ?_]
  · rw [Leaf.loss,← integral_const_mul]
    refine integral_mono ((mult ip).sub' (mult iv)).abs.integrableOn
      (F.gap_int.const_mul L).integrableOn ?_
    intro i
    simp only [← mul_sub,abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using d (F.s.foot i))
      (err i) (abs_nonneg _) ((norm_nonneg _).trans (d (F.s.foot i)))
  · intro i hi
    rw [guard hz e (F.s.foot i) (fun a => hi (h a)),zero_mul,zero_mul,
      sub_self,abs_zero]


def action (Q : Set Pt) (σ : Bump) (z : Pt) (F : Leaf Ω C) :=
  (∫ t in Q, grad σ e₁ z t * F.X t) + (∫ t in Q, grad σ e₂ z t * F.Y t)

theorem action_lim {F : ℕ → Leaf Ω C} (hz : z ∈ Core Q σ) (h : Q ⊆ Ω)
    (mΩ : MeasurableSet Ω)
    (loss : Tendsto (fun j => (F j).loss) atTop (𝓝 0))
    (tips : Tendsto (fun j => (F j).tips) atTop (𝓝 0)) :
    Tendsto (fun j => action Q σ z (F j)) atTop (𝓝 0) := by
  obtain ⟨A,a⟩ := (grad_bd σ e₁ z).2
  obtain ⟨B,b⟩ := (grad_bd σ e₂ z).2
  have test := valid (show closedBall z σ.rOut ⊆ Q from interior_subset hz) h
  obtain ⟨M,m⟩ := test.cp.exists_bound_of_continuous test.reg.continuous
  have hh := ((loss.const_mul A).add (loss.const_mul B)).add (tips.const_mul M)
  simp only [mul_zero,add_zero] at hh
  refine squeeze_zero_norm (fun j => ?_) hh
  let f := F j
  have px := diff_guard f hz h e₁ a f.ix f.ip f.s.ix
    (fun _ => le_add_of_nonneg_right (abs_nonneg _)) f.px
  have py := diff_guard f hz h e₂ b f.iy f.iq f.s.iy
    (fun _ => le_add_of_nonneg_left (abs_nonneg _)) f.py
  have u := f.s.source test
  rw [test_deriv,test_deriv,Cargo.test_neg,Cargo.test_neg,← neg_add,abs_neg] at u
  have v := norm_integral_le_of_norm_le_const (μ := f.s.endpoints Ω)
    (Eventually.of_forall m)
  rw [f.s.endpoints_mass mΩ,Real.norm_eq_abs] at v
  have c := u.trans ((le_abs_self _).trans v)
  change |(∫ i, grad σ e₁ z (f.s.foot i) * f.s.vx i ∂f.s.law) +
    (∫ i, grad σ e₂ z (f.s.foot i) * f.s.vy i ∂f.s.law)| ≤ M * f.tips at c
  have add4 (x y p q r s l : ℝ) (i : |x - p| ≤ r) (k : |y - q| ≤ s)
      (w : |p+q| ≤ l) : |x+y| ≤ r + s + l := by
    rw [show x+y=(x-p)+(y-q)+(p+q) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add i k)) w)
  rw [Real.norm_eq_abs]
  exact add4 _ _ _ _ _ _ _ px py c

end Mom101.Escape
