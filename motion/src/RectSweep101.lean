import RectVelocity101
namespace Rect101.Shift.Cut.Sight
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Sweep
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  
/-- A single family of bounded signed crossings. -/
structure Data (A B : Type) [MeasurableSpace A] [MeasurableSpace B] where
  μ : Measure B
  fin : IsFiniteMeasure μ
  T : A × B → ℝ
  mt : Measurable T
  law : ∀ a, μ.map (fun j => T (a,j)) = volume.restrict (Ioc (0:ℝ) 1)
  u : A × B → Pt
  mu : Measurable u
  b : A → Pt
  mb : Measurable b
  K : ℝ≥0
  bd : ∀ i, ‖u i‖ ≤ K
  pos : ∀ a, ∃ f : Pt →L[ℝ] ℝ, ∀ᵐ j ∂μ, 0 < f (u (a,j))

attribute [instance] Data.fin
namespace Data
variable (D : Data A B)

def path (i : A × ℝ) : Pt :=
  D.b i.1 + ∫ j in {j | D.T (i.1,j) ≤ i.2}, D.u (i.1,j) ∂D.μ

theorem meas : Measurable D.path := by
  let g : (A × ℝ) × B → A × B := fun i => (i.1.1,i.2)
  have mg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let h : Set ((A × ℝ) × B) := {i | D.T (g i) ≤ i.1.2}
  have mh : MeasurableSet h :=
    measurableSet_le (D.mt.comp mg) (measurable_snd.comp measurable_fst)
  have m := ((D.mu.comp mg).indicator mh).stronglyMeasurable.integral_prod_right' (ν := D.μ)
  convert ((D.mb.comp measurable_fst).add m.measurable) using 1
  ext1 i
  symm
  change D.b i.1 + ∫ j, {j | D.T (i.1,j) ≤ i.2}.indicator
    (fun j => D.u (i.1,j)) j ∂D.μ = _
  have ms : MeasurableSet {j | D.T (i.1,j) ≤ i.2} :=
    measurableSet_le (D.mt.comp measurable_prodMk_left) measurable_const
  rw [integral_indicator ms]
  rfl

theorem int (a : A) : Integrable (fun j => D.u (a,j)) D.μ :=
  (integrable_const (D.K:ℝ)).mono'
    ((D.mu.comp measurable_prodMk_left).aestronglyMeasurable)
    (Eventually.of_forall fun j => D.bd (a,j))

theorem diff (a : A) {p q : ℝ} (pq : p ≤ q) :
    D.path (a,q) - D.path (a,p) =
      ∫ j in (fun j => D.T (a,j)) ⁻¹' Ioc p q, D.u (a,j) ∂D.μ := by
  have e : (fun j => D.T (a,j)) ⁻¹' Ioc p q =
      {j | D.T (a,j) ≤ q} \ {j | D.T (a,j) ≤ p} := by
    ext j
    simp only [mem_preimage,mem_Ioc,Set.mem_sdiff,mem_ofPred_eq,not_le,and_comm]
  have sub : {j | D.T (a,j) ≤ p} ⊆ {j | D.T (a,j) ≤ q} := fun _ h => le_trans h pq
  have ms : MeasurableSet {j | D.T (a,j) ≤ p} :=
    measurableSet_le (D.mt.comp measurable_prodMk_left) measurable_const
  rw [e,setIntegral_sdiff ms (D.int a).integrableOn sub,path,path]
  simp

theorem lip (a : A) : LipschitzWith D.K (fun t => D.path (a,t)) := by
  have c (p q : ℝ) (pq : p ≤ q) :
      Dist.dist (D.path (a,q)) (D.path (a,p)) ≤ D.K * Dist.dist q p := by
    rw [dist_eq_norm,D.diff a pq]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun j _ => D.bd (a,j))).trans (mul_le_mul_of_nonneg_left ?_ D.K.coe_nonneg)
    have m : Measurable (fun j => D.T (a,j)) := D.mt.comp measurable_prodMk_left
    rw [Measure.real,← Measure.map_apply m measurableSet_Ioc,D.law]
    refine (ENNReal.toReal_mono (measure_Ioc_lt_top (μ := volume) (a := p) (b := q)).ne (Measure.restrict_le_self _)).trans ?_
    change volume.real (Ioc p q) ≤ _
    rw [Real.volume_real_Ioc,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr pq),
      max_eq_left (sub_nonneg.mpr pq)]
  refine lipschitzWith_iff_dist_le_mul.mpr fun p q => ?_
  rcases le_total p q with h | h
  · simpa only [dist_comm] using c p q h
  · exact c q p h

theorem forward (a : A) :
    ∃ (f : Pt →L[ℝ] ℝ) (ρ : Measure ℝ), IsFiniteMeasure ρ ∧
      ρ ≪ volume ∧ volume.restrict (Ioc (0:ℝ) 1) ≪ ρ ∧
      ∀ t ∈ Ioo (0:ℝ) 1, f (D.path (a,t)) - f (D.path (a,0)) = ρ.real (Ioc 0 t) := by
  obtain ⟨f,pf⟩ := D.pos a
  let w := fun j => ENNReal.ofReal (f (D.u (a,j)))
  have mw : Measurable w :=
    (f.continuous.measurable.comp (D.mu.comp measurable_prodMk_left)).ennreal_ofReal
  have fin : IsFiniteMeasure (D.μ.withDensity w) :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal (pf.mono (fun _ h => h.le))).mp
      (f.integrable_comp (D.int a)).hasFiniteIntegral).ne
  have rev : D.μ ≪ D.μ.withDensity w := by
    apply Measure.AbsolutelyContinuous.mk
    intro s _ h
    rw [withDensity_apply_eq_zero mw] at h
    refine le_bot_iff.mp ((measure_mono_ae ?_).trans h.le)
    filter_upwards [pf] with j hj
    exact fun t => ⟨ENNReal.ofReal_ne_zero_iff.mpr hj,t⟩
  have m : Measurable (fun j => D.T (a,j)) := D.mt.comp measurable_prodMk_left
  have sub := (withDensity_absolutelyContinuous D.μ w).map m
  rw [D.law] at sub
  refine ⟨f,(D.μ.withDensity w).map (fun j => D.T (a,j)),inferInstance,
    sub.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self),
    (D.law a) ▸ rev.map m,?_⟩
  intro t ht
  rw [← map_sub,D.diff a ht.1.le,← f.integral_comp_comm (D.int a).integrableOn,
    Measure.real,Measure.map_apply m measurableSet_Ioc,withDensity_apply _ (m measurableSet_Ioc),
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (pf.mono (fun _ h => h.le)))
      (f.integrable_comp (D.int a)).integrableOn.aestronglyMeasurable]

theorem build [MetricSpace A]
    (ν : Measure A) [IsFiniteMeasure ν]
    (m₀ : Measure (A × ℝ)) (Φ : Pt → Pt)
    (x : C(A,ℝ)) (y : A → ℝ) (s : A → ℝ → ℝ) (K : ℝ) (hk : D.K ≤ K)
    (dom : m₀ ≤ ENNReal.ofReal K • Rect101.Shift.Cut.law ν)
    (bound : m₀.map D.path ≤ ENNReal.ofReal K • volume)
    (line : ∀ᵐ i ∂m₀, MonotoneOn (s i.1) (Ioo 0 1) ∧ ∀ u ∈ Ioo (0:ℝ) 1,
      Φ (move (x i.1) (y i.1) (s i.1 u)) = D.path (i.1,u)) :
    ∃ L : Pool A Φ, L.ν = ν ∧ L.μ = m₀ ∧ L.K = K ∧ L.Γ = D.path ∧
      L.x = x ∧ L.y = y ∧ L.s = s ∧ ∀ᵐ i ∂L.μ, L.vel i ≠ 0 := by
  obtain ⟨v,vm,vb,hd⟩ := velocity (ν := ν) D.meas D.lip (Eventually.of_forall D.forward)
  have ac : m₀ ≪ Rect101.Shift.Cut.law ν :=
    (Measure.absolutelyContinuous_of_le dom).trans Measure.smul_absolutelyContinuous
  exact ⟨⟨ν,inferInstance,m₀,K,D.K.coe_nonneg.trans hk,D.path,D.meas,dom,bound,x,y,s,v,vm,
    fun i => (vb i).trans hk,Eventually.of_forall fun a => ⟨D.K,(D.lip a).lipschitzOnWith⟩,
    hd.mono fun _ t => t.1,line⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ac.ae_le (hd.mono fun _ t => t.2)⟩

end Data
end Sweep
end
end Rect101.Shift.Cut.Sight
