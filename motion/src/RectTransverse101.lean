import RectCalm101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

variable (η : Measure (A × A)) [IsFiniteMeasure η] (ρ : Kernel Pt (A × A)) [IsFiniteKernel ρ]
  (e : volume ⊗ₘ ρ = η.map (fun i => (D.rank (D.point i),i)))
  {C : ℝ} (cp : 0<C) (pair : η ≤ ENNReal.ofReal C • D.ν.prod D.ν)


include e cp pair in
omit [IsFiniteMeasure η] [IsFiniteKernel ρ] in
theorem raw_box {S T : Set A} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (B : Pt →L[ℝ] Pt) (z : Pt) {n : ℕ} {r : ℝ} (rp : 0<r) (rl : r < 1/(n+1:ℝ)) :
    (volume ⊗ₘ ρ).real (box B z r ×ˢ ((S ×ˢ T) ∩ D.mask B n)) / r^2 ≤
      C * (D.passage.real (box B z (((D.K:ℝ)+2)*r) ×ˢ S) / r^2) *
      (D.passage.real (box B z (((D.K:ℝ)+2)*r) ×ˢ T) / r^2) := by
  have g : Measurable (fun i : A × A => (D.rank (D.point i),i)) :=
    (D.mf.comp D.mp).prodMk measurable_id
  have m : MeasurableSet (box B z r) := B.continuous.measurable measurableSet_closedBall
  have ea : (volume ⊗ₘ ρ) (box B z r ×ˢ ((S ×ˢ T) ∩ D.mask B n)) =
      η ((D.rank ∘ D.point) ⁻¹' box B z r ∩ ((S ×ˢ T) ∩ D.mask B n)) := by
    rw [e,Measure.map_apply g (m.prod ((hs.prod ht).inter (D.mask_ms B n)))]
    rfl
  have hg := Measure.le_iff'.mp pair ((D.rank ∘ D.point) ⁻¹' box B z r ∩ ((S ×ˢ T) ∩ D.mask B n))
  rw [Measure.smul_apply,smul_eq_mul] at hg
  have c := D.capture_box (B := B) (z := z) rl hs ht
  have p := (mul_le_mul_right hg ((ENNReal.ofReal r)^2)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_right c _))
  have u := ENNReal.toReal_mono (by finiteness) p
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal rp.le,
    ENNReal.toReal_ofReal cp.le] at u
  simp only [Measure.real,ea]
  field_simp
  rw [mul_comm r ((D.K:ℝ)+2)]
  linarith only [u]

def toll (C : ℝ) (z : Pt) :=
    ENNReal.ofReal (C * ((D.passage.fst.rnDeriv volume z).toReal *
      unitArea * ((D.K:ℝ)+2)^2)^2 / unitArea)

include e cp pair in
theorem box_tests (κ : Kernel Pt A) [IsFiniteKernel κ]
    (ke : D.passage.fst ⊗ₘ κ = D.passage)
    {m : ℕ} (mp : 0<m) (j : Option ℤ) (n : ℕ)
    {S T : Set A} (hs : MeasurableSet S) (ht : MeasurableSet T) :
    ∀ᵐ z ∂volume, (ρ z).restrict (D.mask (tilt m j) n) (S ×ˢ T) ≤
      ((D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹) • (κ z).prod (κ z)) (S ×ˢ T) := by
  have ft : IsFiniteMeasure (volume ⊗ₘ ρ) := by rw [e]; infer_instance
  have f := tilted_kernel volume ρ ((hs.prod ht).inter (D.mask_ms (tilt m j) n)) mp j one_pos
  have lp : 0 < (D.K:ℝ)+2 := by positivity
  have g := tilted_kernel D.passage.fst κ hs mp j lp
  have k := tilted_kernel D.passage.fst κ ht mp j lp
  filter_upwards [f,g,k,Measure.rnDeriv_self (volume : Measure Pt)] with z a b d eq
  simp only [one_pow,one_mul,eq,ENNReal.toReal_one,mul_one] at a
  rw [ke] at b d
  have u := le_of_tendsto_of_tendsto a ((b.const_mul C).mul d) (by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0<1/(n+1:ℝ))] with r hr
    exact D.raw_box η ρ e cp pair hs ht (tilt m j) z hr.1 hr.2)
  rw [Measure.restrict_apply (hs.prod ht),Measure.smul_apply,smul_eq_mul,Measure.prod_prod]
  have c := unitArea_pos
  have p : 0<(m:ℝ) := by exact_mod_cast mp
  unfold toll
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ z) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (κ z) S),
    ← ENNReal.ofReal_toReal (measure_ne_top (κ z) T),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ c]
  simp only [Measure.real] at u
  apply le_of_mul_le_mul_right _ (inv_pos.mpr p)
  linarith only [u]

theorem combined {Y I : Type} [MeasurableSpace Y] [Countable I] [Nonempty I]
    (μ ν : Measure Y) (S : I → Set Y) (ms : ∀ i, MeasurableSet (S i))
    (dom : ∀ i, μ.restrict (S i) ≤ ν) :
    μ (⋃ i, S i) ≤ ν univ := by
  classical
  obtain ⟨g,onto⟩ := exists_surjective_nat I
  let P := fun n => S (g n)
  have h := MeasurableSet.disjointed (show ∀ n, MeasurableSet (P n) from fun n => ms _)
  have e : ⋃ n, disjointed P n = ⋃ i, S i := iUnion_disjointed.trans (onto.iUnion_comp S)
  rw [← e]
  refine le_trans ?_ (measure_mono (μ := ν) (subset_univ (⋃ n, disjointed P n)))
  rw [measure_iUnion (disjoint_disjointed P) h,measure_iUnion (disjoint_disjointed P) h]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have u := Measure.le_iff'.mp (dom (g n)) (disjointed P n)
  rw [Measure.restrict_apply (h n),inter_eq_self_of_subset_left (disjointed_subset P n)] at u
  exact u

def foldSet (m : ℕ) := ⋃ i : Option ℤ × ℕ, D.mask (tilt m i.1) i.2

theorem fold_ms (m : ℕ) : MeasurableSet (D.foldSet m) :=
  MeasurableSet.iUnion fun _ => D.mask_ms _ _

variable [SecondCountableTopology A] [CompactSpace A] [Nonempty A]

include e cp pair in
theorem fold_cost {m : ℕ} (mp : 0<m) :
    ∀ᵐ z ∂volume, ρ z (D.foldSet m) ≤ D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹ := by
  let κ := D.passage.condKernel
  have ke := D.passage.disintegrate κ
  let ν := fun z => (D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹) • (κ z).prod (κ z)
  have fin (z : Pt) : IsFiniteMeasure (ν z) := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (measure_lt_top _ _)
  have a : ∀ᵐ z ∂volume, ∀ i : Option ℤ × ℕ, (ρ z).restrict (D.mask (tilt m i.1) i.2) ≤ ν z :=
    ae_all_iff.mpr fun i => rectangle_tests volume
      (fun z => (ρ z).restrict (D.mask (tilt m i.1) i.2)) ν
      (fun _ _ => D.box_tests η ρ e cp pair κ ke mp i.1 i.2)
  filter_upwards [a] with z hz
  have w := combined (ρ z) (ν z) (fun i : Option ℤ × ℕ => D.mask (tilt m i.1) i.2)
    (fun _ => D.mask_ms _ _) hz
  unfold ν at w
  rwa [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at w

def pinned := ⋂ m : ℕ, D.foldSet (m+1)
omit [SecondCountableTopology A] [CompactSpace A] [Nonempty A] in
theorem pinned_ms : MeasurableSet D.pinned := MeasurableSet.iInter fun _ => D.fold_ms _

include e cp pair in
theorem null_pinned : η D.pinned = 0 := by
  have h : ∀ᵐ z ∂volume, ρ z D.pinned = 0 := by
    have a : ∀ᵐ z ∂volume, ∀ n : ℕ,
        ρ z (D.foldSet (n+1)) ≤ D.toll C z * ENNReal.ofReal ((n+1:ℕ):ℝ)⁻¹ :=
      ae_all_iff.mpr fun _ => D.fold_cost η ρ e cp pair (Nat.succ_pos _)
    filter_upwards [a] with z hz
    have te : Tendsto (fun n : ℕ=> 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have l := ENNReal.tendsto_ofReal te
    have k := ENNReal.tendsto_mul (a := D.toll C z) (b := ENNReal.ofReal 0)
      (Or.inr ENNReal.ofReal_ne_top) (Or.inr ENNReal.ofReal_ne_top)
    have u := k.comp (tendsto_const_nhds.prodMk_nhds l)
    rw [ENNReal.ofReal_zero,mul_zero] at u
    refine le_bot_iff.mp (ge_of_tendsto u (Eventually.of_forall fun n => ?_))
    refine (measure_mono (iInter_subset (fun m => D.foldSet (m+1)) n)).trans ?_
    simpa only [one_div,Function.comp_apply,Nat.cast_add,Nat.cast_one] using hz n
  have q := Measure.compProd_apply_prod (μ := (volume : Measure Pt)) (κ := ρ)
    MeasurableSet.univ D.pinned_ms
  rw [Measure.restrict_univ,lintegral_congr_ae h,lintegral_const,zero_mul,e] at q
  have mg : Measurable (fun i : A × A => (D.rank (D.point i),i)) :=
    (D.mf.comp D.mp).prodMk measurable_id
  rw [Measure.map_apply mg (MeasurableSet.univ.prod D.pinned_ms),
    show (fun i : A × A => (D.rank (D.point i),i)) ⁻¹' (univ ×ˢ D.pinned) = D.pinned by
      ext; simp] at q
  exact q

def tangent (i : A × A) := deriv (fun t => D.sweep.path (i.1,t)) (D.quant i)
omit [SecondCountableTopology A] [CompactSpace A] [Nonempty A] in
theorem mtangent : Measurable D.tangent :=
  (velocity_meas D.sweep.meas (fun a => (D.sweep.lip a).continuous)).comp D.mpa

omit [SecondCountableTopology A] [CompactSpace A] [Nonempty A] in
theorem tangent_bd (i : A × A) : ‖D.tangent i‖ ≤ D.K :=
  norm_deriv_le_of_lipschitz (D.sweep.lip i.1)

omit [SecondCountableTopology A] [CompactSpace A] [Nonempty A] in
theorem tangent_ok :
    ∀ᵐ i ∂D.ν.prod D.ν, HasDerivAt (fun t => D.sweep.path (i.1,t)) (D.tangent i) (D.quant i) := by
  obtain ⟨v,_,_,hv⟩ := velocity (ν := D.ν) D.sweep.meas D.sweep.lip
    (Eventually.of_forall D.sweep.forward)
  rw [← D.push_prod] at hv
  filter_upwards [ae_of_ae_map D.mpa.aemeasurable hv] with i hi
  have d : HasDerivAt (fun t => D.sweep.path (i.1,t)) (v (D.params i)) (D.quant i) := hi.1
  exact d.differentiableAt.hasDerivAt

include cp pair in
theorem transverse {H : ℝ} (hp : 0 ≤ H)
    (bound : η.map (D.rank ∘ D.point) ≤ ENNReal.ofReal H • volume) :
    ∀ᵐ i ∂η, (D.tangent i).1 * (D.tangent i.swap).2 ≠ (D.tangent i).2 * (D.tangent i.swap).1 := by
  let Q := fun i : A × A => (D.rank (D.point i),i)
  have g : Measurable Q := (D.mf.comp D.mp).prodMk measurable_id
  have a : (η.map Q).fst ≤ ENNReal.ofReal H • volume := by
    rw [Measure.fst,Measure.map_map measurable_fst g]
    exact bound
  obtain ⟨θ,ft,_,e⟩ := overArea _ hp a
  have p := D.null_pinned η θ e cp pair
  have off : ∀ᵐ i ∂η, i ∉ D.pinned := by simp only [ae_iff,not_not]; exact p
  have ac := (Measure.absolutelyContinuous_of_le pair).trans Measure.smul_absolutelyContinuous
  have h := D.tangent_ok
  have s := h
  rw [← Measure.prod_swap (μ := D.ν) (ν := D.ν)] at s
  filter_upwards [off,ac.ae_le h,ac.ae_le (ae_of_ae_map measurable_swap.aemeasurable s)]
    with i no dt ds
  intro eq
  apply no
  apply mem_iInter.mpr
  intro m
  obtain ⟨j,u,v⟩ := tilt_fit (m+1) eq
  obtain ⟨k,hk⟩ := D.calm_deriv _ (i := i) dt (u.trans (D.tangent_bd _))
  obtain ⟨l,hl⟩ := D.calm_deriv _ (i := i.swap) ds (v.trans (D.tangent_bd _))
  exact mem_iUnion.mpr ⟨(j,max k l),D.calm_mono _ (le_max_left _ _) hk,
    D.calm_mono _ (le_max_right _ _) hl⟩

#print axioms transverse

end
end Rect101.Shift.Cut.Sight.Cloud
