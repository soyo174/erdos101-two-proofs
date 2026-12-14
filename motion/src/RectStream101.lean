import RectMatched101
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section


variable {Ω : Set Pt} {u : Fn}

theorem LocalTest.lip (h : LocalTest Ω u) : ∃ K : NNReal, LipschitzWith K u := by
  obtain ⟨B,b⟩ := (h.cp.fderiv ℝ).exists_bound_of_continuous
    (h.reg.continuous_fderiv one_ne_zero)
  refine ⟨⟨B,(norm_nonneg _).trans (b 0)⟩,
    lipschitzWith_of_nnnorm_fderiv_le (h.reg.differentiable one_ne_zero) ?_⟩
  exact fun t => NNReal.coe_le_coe.mp (b t)

theorem LocalTest.partial_int (h : LocalTest Ω u) (A : Cargo) (e : Pt) :
    Integrable (fun a => Cargo.partialD u e (A.pt a) * A.val a) A.μ := by
  obtain ⟨_,b⟩ := Cargo.partial_bound h.reg h.cp e
  have pc : Continuous (Cargo.partialD u e) :=
    (h.reg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact A.wt.bdd_mul (pc.measurable.comp A.loc).aestronglyMeasurable
    (Eventually.of_forall fun a => b (A.pt a))

theorem LocalTest.momentum (h : LocalTest Ω u)
    {γ v : ℝ → Pt} {a b : ℝ} {K : NNReal} (x : ℝ)
    (ab : a ≤ b) (lp : LipschitzOnWith K γ (Icc a b))
    (ev : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt γ (v t) t) :
    (∫ t in Ioc a b, Cargo.partialD u e₁ (γ t) * (x * (v t).1) +
      Cargo.partialD u e₂ (γ t) * (x * (v t).2)) = x * (u (γ b) - u (γ a)) := by
  obtain ⟨L,y⟩ := h.lip
  have g : LipschitzOnWith (L*K) (u ∘ γ) (uIcc a b) := by
    rw [uIcc_of_le ab]
    exact y.comp_lipschitzOnWith lp
  have eq := g.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ab] at eq
  change _ = x * ((u ∘ γ) b - (u ∘ γ) a)
  rw [← eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ev] with t d
  have r := ((h.reg.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t d).deriv
  rw [r]
  have vdec : ∀ m : Pt →L[ℝ] ℝ, m (v t) = (v t).1 * m e₁ + (v t).2 * m e₂ := by
    intro m
    have ve : (v t).1 • e₁ + (v t).2 • e₂ = v t := by
      ext <;> simp [e₁,e₂]
    have w := congrArg m ve
    rw [map_add, map_smul,map_smul,smul_eq_mul,smul_eq_mul] at w
    exact w.symm
  rw [vdec]
  unfold Cargo.partialD
  ring

def onBand {ι : Type} (a b : ι → ℝ) (w : ι → ℝ) (q : ι → ℝ → ℝ) (z : ι × ℝ) : ℝ :=
  (Ioc (a z.1) (b z.1)).indicator (fun t => w z.1 * q z.1 t) z.2

/-- Piecewise constant leaf coefficients: index the intervals separately.
The law need not be discrete. The derivative is for the *scaled* location. -/
structure Stream where
  ι : Type
  [space : MeasurableSpace ι]
  m : Measure ι
  fm : IsFiniteMeasure m
  w : ι → ℝ
  M : ℝ
  pos : 0 ≤ M
  bw : ∀ᵐ i ∂m, |w i| ≤ M
  a : ι → ℝ
  b : ι → ℝ
  γ : ι → ℝ → Pt
  v : ι → ℝ → Pt
  mγ : Measurable (Function.uncurry γ)
  orig : Measurable (fun i => γ i (a i))
  dest : Measurable (fun i => γ i (b i))
  nice : ∀ᵐ i ∂m, a i ≤ b i ∧ (∃ K, LipschitzOnWith K (γ i) (Icc (a i) (b i))) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (a i) (b i)), HasDerivAt (γ i) (v i t) t)
  ix : Integrable (onBand a b w (fun i t => (v i t).1)) (m.prod volume)
  iy : Integrable (onBand a b w (fun i t => (v i t).2)) (m.prod volume)

attribute [instance] Stream.space Stream.fm

namespace Stream
variable (s : Stream)

def A : Cargo := ⟨s.ι × ℝ,s.m.prod volume,Function.uncurry s.γ,
  onBand s.a s.b s.w (fun i t => (s.v i t).1),s.mγ,s.ix⟩
def B : Cargo := ⟨s.ι × ℝ,s.m.prod volume,Function.uncurry s.γ,
  onBand s.a s.b s.w (fun i t => (s.v i t).2),s.mγ,s.iy⟩
def P (i : s.ι) := s.γ i (s.a i)
def Q (i : s.ι) := s.γ i (s.b i)

def endpoints (Ω : Set Pt) :=
  ENNReal.ofReal s.M • ((s.m.map s.P + s.m.map s.Q).restrict Ω)

instance finiteEnds : IsFiniteMeasure (s.endpoints Ω) := by
  constructor
  unfold endpoints
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)

theorem endpoints_mass (hΩ : MeasurableSet Ω) :
    (s.endpoints Ω).real univ =
    s.M * (s.m.real (s.P ⁻¹' Ω) + s.m.real (s.Q ⁻¹' Ω)) := by
  unfold endpoints Measure.real
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal s.pos,
    Measure.restrict_apply_univ,Measure.add_apply,ENNReal.toReal_add (by finiteness)
    (by finiteness),Measure.map_apply (show Measurable s.P from s.orig) hΩ,
    Measure.map_apply (show Measurable s.Q from s.dest) hΩ]

theorem endpoints_test (h : LocalTest Ω u) :
    (∫ z, u z ∂s.endpoints Ω) = ∫ i, s.M * (u (s.P i) + u (s.Q i)) ∂s.m := by
  have ip : Integrable u (s.m.map s.P) := h.reg.continuous.integrable_of_hasCompactSupport h.cp
  have iq : Integrable u (s.m.map s.Q) := h.reg.continuous.integrable_of_hasCompactSupport h.cp
  have mp : Measurable s.P := s.orig
  have mq : Measurable s.Q := s.dest
  unfold endpoints
  rw [integral_smul_measure, ENNReal.toReal_ofReal s.pos,smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      by_contra hne; exact hz (h.supp (subset_tsupport u hne))),
    integral_add_measure ip iq,integral_map mp.aemeasurable ip.aestronglyMeasurable,
    integral_map mq.aemeasurable iq.aestronglyMeasurable,integral_const_mul]
  exact congrArg (s.M * ·) (integral_add (ip.comp_measurable mp) (iq.comp_measurable mq)).symm


/-- The measure-valued divergence is a sum of endpoints. There is no
derivative of the scalar weight on any one of the chosen pieces. -/
theorem source (h : LocalTest Ω u) :
    |s.A.test (Cargo.partialD u e₁) + s.B.test (Cargo.partialD u e₂)| ≤
    ∫ z, u z ∂s.endpoints Ω := by
  let p : s.ι × ℝ → ℝ := fun z => Cargo.partialD u e₁ (s.γ z.1 z.2) *
    onBand s.a s.b s.w (fun i t => (s.v i t).1) z
  let q : s.ι × ℝ → ℝ := fun z => Cargo.partialD u e₂ (s.γ z.1 z.2) *
    onBand s.a s.b s.w (fun i t => (s.v i t).2) z
  have ip : Integrable p (s.m.prod volume) := h.partial_int s.A e₁
  have iq : Integrable q (s.m.prod volume) := h.partial_int s.B e₂
  have ii : Integrable (fun i => s.M * (u (s.P i) + u (s.Q i))) s.m :=
    (((h.reg.continuous.integrable_of_hasCompactSupport (μ := s.m.map s.P) h.cp).comp_measurable
      (show Measurable s.P from s.orig)).add
      ((h.reg.continuous.integrable_of_hasCompactSupport (μ := s.m.map s.Q) h.cp).comp_measurable
      (show Measurable s.Q from s.dest))).const_mul s.M
  change |(∫ z, p z ∂s.m.prod volume) + (∫ z, q z ∂s.m.prod volume)| ≤ _
  rw [← integral_add ip iq,integral_prod (fun z => p z + q z) (ip.add iq),s.endpoints_test h]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (ip.add iq).integral_prod_left.abs ii ?_)
  filter_upwards [s.bw,s.nice] with i w ab
  obtain ⟨a,⟨K,l⟩,d⟩ := ab
  have e : (∫ t, (p+q) (i,t)) = s.w i * (u (s.Q i) - u (s.P i)) := by
    have y := h.momentum (s.w i) a l d
    rw [←integral_indicator measurableSet_Ioc] at y
    refine Eq.trans ?_ y
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Ioc (s.a i) (s.b i) <;> simp [p,q,onBand,ht]
  change |∫ t, (p+q) (i,t)| ≤ _
  rw [e,abs_mul]
  refine mul_le_mul w ?_ (abs_nonneg _) s.pos
  rw [add_comm (u (s.P i))]
  simpa only [abs_of_nonneg (h.pos (s.Q i)),abs_of_nonneg (h.pos (s.P i))] using
    (abs_sub (u (s.Q i)) (u (s.P i)))

end Stream
end
end Rect101.Shift
