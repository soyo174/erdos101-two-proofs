import MomentRead101

open MeasureTheory Filter Topology Set
noncomputable section
namespace Mom101

variable {X Z : Type*} [MeasurableSpace Z] [MeasurableSpace X]

theorem square_measurable {K : Z → Measure X}
    [∀ z, IsFiniteMeasure (K z)] (h : Measurable K) :
    Measurable (fun z => (K z).prod (K z)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have b (S : Set X) (hs : MeasurableSet S) : Measurable (fun z => K z S) :=
    (Measure.measurable_coe hs).comp h
  induction s, hs using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    simp_rw [Measure.prod_prod]
    exact (b s hs).mul (b t ht)
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _), ← univ_prod_univ, Measure.prod_prod]
    exact ((b univ MeasurableSet.univ).mul (b univ MeasurableSet.univ)).sub ih
  | iUnion f hd hm ih =>
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum ih

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
  {m : Measure Z} {B : ℝ}

theorem pick_measurable {K : Z → Measure X}
    [∀ z, IsFiniteMeasure (K z)] (h : Measurable K) (t : Test X) :
    Measurable (fun z => ∫ a, t a ∂K z) := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (cint _ _)]
  exact ((Measure.measurable_lintegral t.continuous.measurable.ennreal_ofReal).comp h).ennreal_toReal.sub
    (((Measure.measurable_lintegral t.continuous.measurable.neg.ennreal_ofReal).comp h).ennreal_toReal)

theorem pick_bdd {K : Z → Measure X}
    [∀ z, IsFiniteMeasure (K z)] (h : Measurable K)
    (b : ∀ᵐ z ∂m, (K z).real univ ≤ B) (t : Test X) :
    Bdd m (B * ‖t‖) (fun z => ∫ a, t a ∂K z) := by
  refine ⟨(pick_measurable h t).aestronglyMeasurable, ?_⟩
  filter_upwards [b] with z hz
  have q := integral_mono (cint (K z) t).norm (integrable_const ‖t‖) t.norm_coe_le_norm
  rw [integral_const, smul_eq_mul] at q
  exact norm_integral_le_integral_norm _ |>.trans (q.trans (mul_le_mul_of_nonneg_right hz
    (norm_nonneg _)))

def Law.ofKernel [IsFiniteMeasure m] [SecondCountableTopology X]
    (K : Z → Measure X) [∀ z, IsFiniteMeasure (K z)] (h : Measurable K)
    (b : ∀ᵐ z ∂m, (K z).real univ ≤ B) : Law m X where
  atZ := K
  finite _ := inferInstance
  ints t := by
    refine (pick_bdd (B := B*B) (square_measurable h) ?_ t).integrable
    filter_upwards [b] with z hz
    rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_le_mul hz hz measureReal_nonneg (measureReal_nonneg.trans hz)

end Mom101

