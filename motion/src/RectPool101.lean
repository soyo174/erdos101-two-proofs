import RectMarginal101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
noncomputable section

theorem bounded_rn {Y : Type} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν] {K : ℝ}
    (b : μ ≤ ENNReal.ofReal K • ν) :
    ∃ f : Y → ℝ≥0∞, Measurable f ∧ (∀i,f i ≤ ENNReal.ofReal K) ∧ ν.withDensity f = μ := by
  have ac := (Measure.absolutelyContinuous_of_le b).trans Measure.smul_absolutelyContinuous
  have e := μ.withDensity_rnDeriv_eq ν ac
  have u : μ.rnDeriv ν ≤ᵐ[ν] fun _ => ENNReal.ofReal K := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) ?_
    intro s ms _
    rw [←withDensity_apply _ ms,e,setLIntegral_const]
    exact b s
  refine ⟨_,(μ.measurable_rnDeriv ν).min (measurable_const (a:=ENNReal.ofReal K)),
    fun _ => min_le_right _ _,?_⟩
  refine (withDensity_congr_ae ?_).trans e
  exact u.mono fun _ a => min_eq_left a

theorem overArea {J : Type} [MeasurableSpace J] [StandardBorelSpace J] [Nonempty J]
    (μ : Measure (Pt × J)) [IsFiniteMeasure μ] {K : ℝ} (hk : 0 ≤ K)
    (b : μ.fst ≤ ENNReal.ofReal K • volume) :
    ∃ β : Kernel Pt J, IsFiniteKernel β ∧ (∀ x,(β x).real univ ≤ K) ∧ volume ⊗ₘ β = μ := by
  obtain ⟨f,mf,c,e⟩ := bounded_rn _ _ b
  let β : Kernel Pt J := ⟨fun x => f x • μ.condKernel x,by
    apply Measure.measurable_of_measurable_coe
    intro S ms
    exact mf.mul (μ.condKernel.measurable_coe ms)⟩
  have u (x) : β x univ ≤ ENNReal.ofReal K := by
    change (f x • μ.condKernel x) univ ≤ _
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact c x
  have fi : IsFiniteKernel β := ⟨_, ENNReal.ofReal_lt_top,u⟩
  refine ⟨β,fi,fun x => ?_,?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (u x)).trans_eq
      (ENNReal.toReal_ofReal hk)
  · refine Eq.trans ?_ (μ.disintegrate μ.condKernel)
    ext S ms
    rw [Measure.compProd_apply ms,Measure.compProd_apply ms,←e,
      lintegral_withDensity_eq_lintegral_mul _ mf
        (Kernel.measurable_kernel_prodMk_left (κ:=μ.condKernel) ms)]
    rfl

namespace Sight

/-- Scalar domination on incidence parameters and on the rank plane.
No kernel, conditional vector law, or density function forms part of this input. -/
structure Pool (A : Type) [MetricSpace A] [MeasurableSpace A] (Φ : Pt → Pt) where
  ν : Measure A
  fin : IsFiniteMeasure ν
  μ : Measure (A × ℝ)
  K : ℝ
  hk : 0 ≤ K
  Γ : A × ℝ → Pt
  gm : Measurable Γ
  dom : μ ≤ ENNReal.ofReal K • law ν
  bound : μ.map Γ ≤ ENNReal.ofReal K • volume
  x : C(A,ℝ)
  y : A → ℝ
  s : A → ℝ → ℝ
  vel : A × ℝ → Pt
  vm : Measurable vel
  vb : ∀ i, ‖vel i‖ ≤ K
  leaf : ∀ᵐ a ∂ν, ∃ L, LipschitzOnWith L (fun t => Γ (a,t)) (Icc 0 1)
  deriv : ∀ᵐ i ∂law ν, HasDerivAt (fun t => Γ (i.1,t)) (vel i) i.2
  line : ∀ᵐ i ∂μ, MonotoneOn (s i.1) (Ioo 0 1) ∧ ∀ u ∈ Ioo (0:ℝ) 1,
    Φ (move (x i.1) (y i.1) (s i.1 u)) = Γ (i.1,u)

attribute [instance] Pool.fin
namespace Pool
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} (L : Pool A Φ)
abbrev Tag := A × Metric.closedBall (0 : Pt) L.K

instance : IsFiniteMeasure L.μ :=
  ⟨(L.dom univ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

def tag (i : A × ℝ) : L.Tag :=
  (i.1,⟨L.vel i,by simpa using L.vb i⟩)

omit [CompactSpace A] [Nonempty A] [SecondCountableTopology A] [BorelSpace A] in
theorem mt : Measurable L.tag :=
  measurable_fst.prodMk (L.vm.subtype_mk)

def joint : Measure (Pt × L.Tag) :=
  L.μ.map (fun i => (L.Γ i,L.tag i))

instance : IsFiniteMeasure L.joint := by unfold joint; infer_instance

theorem spatial : ∃ β : Kernel Pt L.Tag, IsFiniteKernel β ∧
    (∀ x, (β x).real univ ≤ L.K) ∧ volume ⊗ₘ β = L.joint := by
  have : Nonempty L.Tag :=
    ⟨Classical.arbitrary A, 0, Metric.mem_closedBall_self L.hk⟩
  apply overArea L.joint L.hk
  rw [Measure.fst,joint,Measure.map_map measurable_fst (L.gm.prodMk L.mt)]
  exact L.bound

omit [CompactSpace A] [Nonempty A] [SecondCountableTopology A] [BorelSpace A] in
theorem clock : ∃ θ : A × ℝ → ℝ, Measurable θ ∧
    (∀ i, θ i ∈ Icc 0 L.K) ∧
    (law L.ν).withDensity (fun i => ENNReal.ofReal (θ i)) = L.μ := by
  obtain ⟨f,mf,b,e⟩ := bounded_rn L.μ (law L.ν) L.dom
  have fin (i) : f i ≠ ∞ := ((b i).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun i => (f i).toReal,mf.ennreal_toReal,fun i => ⟨ENNReal.toReal_nonneg,
    ((ENNReal.toReal_le_toReal (fin i) ENNReal.ofReal_ne_top).mpr (b i)).trans_eq
      (ENNReal.toReal_ofReal L.hk)⟩,?_⟩
  simp_rw [ENNReal.ofReal_toReal (fin _)]
  exact e

def fiber : Fiber A L.Tag where
  ν := L.ν
  fin := L.fin
  Γ := L.Γ
  mark := L.tag
  θ := L.clock.choose
  β := L.spatial.choose
  fixed := L.spatial.choose_spec.1
  K := L.K
  hk := L.hk
  mass := Eventually.of_forall L.spatial.choose_spec.2.1
  meas := L.gm
  tag := L.mt
  wt := L.clock.choose_spec.1
  limit := L.clock.choose_spec.2.1
  push := by
    rw [L.clock.choose_spec.2.2,L.spatial.choose_spec.2.2]
    rfl

theorem retained {p : A × ℝ → Prop} (h : ∀ᵐ i ∂L.μ, p i) :
    ∀ᵐ i ∂law L.fiber.ν, L.fiber.θ i ≠ 0 → p i := by
  rw [← L.clock.choose_spec.2.2,ae_withDensity_iff L.clock.choose_spec.1.ennreal_ofReal] at h
  exact h.mono fun i hi t => hi (ENNReal.ofReal_ne_zero_iff.mpr
    (lt_of_le_of_ne (L.fiber.limit i).1 (Ne.symm t)))

omit [CompactSpace A] [Nonempty A] [SecondCountableTopology A] [BorelSpace A] in
theorem inside : ∀ᵐ i ∂law L.ν, i.2 ∈ Ioo (0:ℝ) 1 := by
  have b : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (μ := volume) (1:ℝ)
  have u : ∀ᵐ i ∂law L.ν, i.2 ≠ 1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae b)
  have y : ∀ᵐ i ∂law L.ν, i.2 ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem (measurableSet_Ioc.preimage measurable_snd)
  filter_upwards [u,y] with i p hi
  exact ⟨hi.1,hi.2.lt_of_ne p⟩

def physical : Physical L.fiber Φ where
  label := ContinuousMap.fst
  x := L.x
  V := ⟨fun j => j.2.1, continuous_subtype_val.comp continuous_snd⟩
  B := L.K
  bd := fun j => by
    change ‖j.2.1‖ ≤ _
    simpa only [Metric.mem_closedBall,dist_zero_right] using j.2.2
  cap := le_rfl
  leaf := by
    have e : law L.ν = L.ν.prod (volume.restrict (Ioc (0:ℝ) 1)) := by
      have t : {p : A × ℝ | p.2 ∈ Ioc (0:ℝ) 1} = univ ×ˢ Ioc (0:ℝ) 1 := by ext; simp
      rw [law,t,← Measure.prod_restrict,Measure.restrict_univ]
    have h := L.deriv
    rw [e] at h
    exact L.leaf.and (Measure.ae_ae_of_ae_prod h)
  marked := by
    filter_upwards [L.inside,L.deriv,L.retained L.line] with i t d h
    exact fun e => ⟨rfl,t,d,L.y i.1,L.s i.1,(h e).1,(h e).2⟩

end Pool
end Sight
end
end Rect101.Shift.Cut
