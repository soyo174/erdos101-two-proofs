import RectAway101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

theorem by_covers {Y I : Type} [MeasurableSpace Y] [Countable I] [Nonempty I]
    (μ ν : Measure Y) (S : I → Set Y) (ms : ∀ i, MeasurableSet (S i))
    (dom : ∀ i, μ.restrict (S i) ≤ ν) (covers : ∀ᵐ y ∂μ, ∃ i, y ∈ S i) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro T mt
  have d (i : I) : (μ.restrict T).restrict (S i) ≤ ν.restrict T := by
    rw [Measure.restrict_restrict (ms i),inter_comm,← Measure.restrict_restrict mt]
    exact Measure.restrict_mono (Subset.refl _) (dom i)
  have h := combined (μ.restrict T) (ν.restrict T) S ms d
  rw [Measure.restrict_apply_univ] at h
  apply le_trans _ h
  rw [Measure.restrict_apply (MeasurableSet.iUnion ms)]
  exact measure_mono_ae (covers.mono fun _ e t => ⟨mem_iUnion.mpr e,t⟩)

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

theorem sector {z : Pt} (C : Chart D.rank z) {i : A × A} (g : D.GoodLeaf i)
    (eq : D.rank (D.point i) = z) (U : Pt →L[ℝ] Pt) (u : ‖U (ray C.M (D.x i.1))‖ ≤ 1) :
    ∃ n, i ∈ D.calm U n := by
  rw [D.rank_params] at eq
  subst z
  have e : ‖D.tangent i‖ • ray C.M (D.x i.1) = D.tangent i :=
    Sight.line (γ := fun s => D.sweep.path (i.1,s)) (t := D.quant i) C g.1 g.2.2.2.2 _ (D.line i.1).1 (D.line i.1).2
  apply D.calm_deriv U g.2.2.2.2
  conv_lhs => rw [← e,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) u).trans (D.tangent_bd i)

abbrev Gates := ℕ × (Bool × ℤ) × ℕ

def screen (d : ℕ) (g : Gates) := D.mask (incline (g.1+1) g.2.1) g.2.2 ∩ D.away d (g.1+1)

theorem screen_ms (d : ℕ) (g : Gates) : MeasurableSet (D.screen d g) :=
  (D.mask_ms _ _).inter (D.away_ms _ _)

theorem admit {z : Pt} (C : Chart D.rank z) :
    ∃ d, 0<d ∧ ∀ i : A × A, D.GoodLeaf i → D.GoodLeaf i.swap →
      D.x i.1 ≠ D.x i.2 → D.rank (D.point i) = z → ∃ g, i ∈ D.screen d g := by
  obtain ⟨d,dp,h⟩ := aim C.M
  refine ⟨d,dp,?_⟩
  intro i hi hj hi' eq
  obtain ⟨m,mp,bd,j,e,f⟩ := h _ _ hi'
  obtain ⟨a,ha⟩ := D.sector C hi eq _ e
  obtain ⟨b,hb⟩ := D.sector C hj ((congrArg D.rank (D.swap_point i hi')).trans eq) _ f
  cases m with
  | zero => exact False.elim ((lt_irrefl 0) mp)
  | succ m =>
    exact ⟨(m,j,max a b),⟨D.calm_mono _ (le_max_left _ _) ha,
      D.calm_mono _ (le_max_right _ _) hb⟩,bd⟩

variable [SecondCountableTopology A] [CompactSpace A] [Nonempty A]

theorem compensate_fee (δ : Measure (A × A)) [IsFiniteMeasure δ] (B : ℝ≥0∞) (bf : B ≠ ∞)
    (clean : ∀ᵐ i ∂δ, D.x i.1 ≠ D.x i.2)
    (paid : δ.withDensity (fun v => ENNReal.ofReal |D.x v.2-D.x v.1|) ≤ B • D.ν.prod D.ν)
    (π : Kernel Pt (A × A)) [IsFiniteKernel π]
    (raw : volume ⊗ₘ π = δ.map (fun v => (D.rank (D.point v),v))) :
    ∀ᵐ z ∂volume, Nonempty (Chart D.rank z) → ∃ (σ : Measure A) (c : ℝ≥0∞),
      IsFiniteMeasure σ ∧ c ≠ ∞ ∧ π z ≤ c • σ.prod σ := by
  have mf : Measurable (fun v : A × A => ENNReal.ofReal |D.x v.2-D.x v.1|) :=
    (continuous_abs.measurable.comp ((D.mx.comp measurable_snd).sub
      (D.mx.comp measurable_fst))).ennreal_ofReal
  have ac := (withDensity_absolutelyContinuous' mf.aemeasurable
    (clean.mono fun _ h => ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr h.symm)))).trans
    ((Measure.absolutelyContinuous_of_le paid).trans Measure.smul_absolutelyContinuous)
  have t := D.leaves
  rw [← Measure.prod_swap (μ := D.ν) (ν := D.ν)] at t
  have b : ∀ᵐ i ∂δ, D.GoodLeaf i ∧ D.GoodLeaf i.swap ∧ D.x i.1 ≠ D.x i.2 :=
    Eventually.and (ac.ae_le D.leaves) (Eventually.and (ac.ae_le (ae_of_ae_map measurable_swap.aemeasurable t)) clean)
  have m : Measurable (fun i : A × A => (D.rank (D.point i),i)) :=
    (D.mf.comp D.mp).prodMk measurable_id
  have w := witnesses δ m b
  rw [←raw] at w
  let κ := D.passage.condKernel
  have all : ∀ᵐ z ∂volume, ∀ d : ℕ, ∀ g : Gates, (π z).restrict (D.screen (d+1) g) ≤
      D.toll ((B.toReal+1)*((d+1:ℕ):ℝ)) z • (κ z).prod (κ z) :=
    ae_all_iff.mpr fun d => ae_all_iff.mpr fun g =>
      D.single_incline δ B bf paid π raw (Nat.succ_pos d) (Nat.succ_pos g.1) g.2.1 g.2.2
  filter_upwards [all,Measure.ae_ae_of_ae_compProd w] with z hz h
  rintro ⟨C⟩
  obtain ⟨d,dp,a⟩ := D.admit C
  cases d with
  | zero => exact False.elim ((lt_irrefl 0) dp)
  | succ d =>
    refine ⟨κ z,_,inferInstance,ENNReal.ofReal_ne_top,by_covers _ _ _ (D.screen_ms _) (hz d) ?_⟩
    filter_upwards [h] with i hi
    obtain ⟨j,⟨r,s,u⟩,e⟩ := hi
    rw [← show j = i from congrArg Prod.snd e]
    exact a _ r s u (congrArg Prod.fst e)


theorem compensate (δ : Measure (A × A)) [IsFiniteMeasure δ] (B : ℝ≥0∞) (bf : B ≠ ∞)
    (clean : ∀ᵐ i ∂δ, D.x i.1 ≠ D.x i.2)
    (paid : δ.withDensity (fun v => ENNReal.ofReal |D.x v.2-D.x v.1|) ≤ B • D.ν.prod D.ν)
    (π : Kernel Pt (A × A)) [IsFiniteKernel π]
    (raw : volume ⊗ₘ π = δ.map (fun v => (D.rank (D.point v),v))) :
    ∀ᵐ z ∂volume, Nonempty (Chart D.rank z) → ∃ σ : Measure A,
      IsFiniteMeasure σ ∧ π z ≤ σ.prod σ := by
  filter_upwards [D.compensate_fee δ B bf clean paid π raw] with z hz
  intro ch
  obtain ⟨σ,c,fs,fc,h⟩ := hz ch
  have fi : IsFiniteMeasure (c • σ) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top fc.lt_top (measure_lt_top _ _)
  rw [← Measure.prod_smul_left] at h
  exact ⟨c • σ + σ,inferInstance,h.trans (Measure.prod_mono
    (Measure.le_iff.mpr fun s _ => by rw [Measure.add_apply]; exact le_add_right le_rfl)
    (Measure.le_iff.mpr fun s _ => by rw [Measure.add_apply]; exact le_add_left le_rfl))⟩

#print axioms compensate

end
end Rect101.Shift.Cut.Sight.Cloud
