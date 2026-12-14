import ApertureNimbusDust101
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Regular
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
namespace Twins

variable {X H : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompactSpace X]
    [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [CompactSpace H]


omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma island (τ σ : Measure X) [IsFiniteMeasure τ] [IsFiniteMeasure σ] (nz : τ ≠ 0) :
    ∃ (C : ℝ) (A : Set X), 0 < C ∧ MeasurableSet A ∧
      0 < τ A ∧ ∀ U ⊆ A, MeasurableSet U → σ U ≤ ENNReal.ofReal C * τ U := by
  let C := (σ univ).toReal / (τ univ).toReal + 1
  have pos : 0 < (τ univ).toReal :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp nz) (measure_ne_top _ _)
  have cp : 0 < C := by unfold C; positivity
  let μ := ENNReal.ofReal C • τ
  have : IsFiniteMeasure μ := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top τ univ)⟩
  have lt : σ univ < μ univ := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change _ < (ENNReal.ofReal C * τ univ).toReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal cp.le]
    unfold C
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul]
    exact lt_add_of_pos_right _ pos
  obtain ⟨A,ma,he,hc⟩ := hahn_decomposition μ σ
  refine ⟨C,A,cp,ma,?_,fun U h m => he U m h⟩
  by_contra! no
  have null : μ A = 0 := by
    change ENNReal.ofReal C * τ A = 0
    rw [nonpos_iff_eq_zero.mp no,mul_zero]
  apply lt.not_ge
  rw [←measure_add_measure_compl (μ := μ) ma,null,zero_add]
  exact (hc _ ma.compl (Subset.refl _)).trans (measure_mono (subset_univ _))

omit [CompactSpace X] [BorelSpace X] in
lemma thick (τ : Measure X) [IsFiniteMeasure τ] :
    ∀ᵐ x ∂τ, ∀ U : Set X, IsOpen U → x ∈ U → 0 < τ U := by
  have b : ∀ᵐ x ∂τ, ∀ V ∈ countableBasis X, x ∈ V → 0 < τ V := by
    refine (ae_ball_iff (countable_countableBasis X)).mpr fun V _ => ?_
    by_cases z : τ V = 0
    · simp [ae_iff,z]
    exact ae_of_all _ fun _ _ => pos_iff_ne_zero.mpr z
  filter_upwards [b] with x hx U u m
  obtain ⟨V,hv,mem,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open m u
  exact (hx V hv mem).trans_le (measure_mono sub)

lemma witness (τ σ : Measure X) [IsFiniteMeasure τ] [IsFiniteMeasure σ]
    (nz : τ ≠ 0) {p : X → Prop} (ok : ∀ᵐ x ∂τ, p x) :
    ∃ (x : X) (C : ℝ), 0 < C ∧ p x ∧
      ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ B ⊆ U, IsCompact B ∧ 0 < τ B ∧ σ B ≤ ENNReal.ofReal C * τ B := by
  obtain ⟨C,A,cp,ma,pos,m⟩ := island τ σ nz
  have : (ae (τ.restrict A)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp pos.ne')
  obtain ⟨x,tr,px⟩ := ((thick (τ.restrict A)).and (ae_restrict_of_ae ok)).exists
  refine ⟨x,C,cp,px,fun U u hu => ?_⟩
  have lo := tr U u hu
  rw [Measure.restrict_apply u.measurableSet] at lo
  obtain ⟨B,b,bc,lp⟩ := (u.measurableSet.inter ma).exists_lt_isCompact lo
  exact ⟨B,b.trans inter_subset_left,bc,lp,m _ (b.trans inter_subset_right) bc.measurableSet⟩

end Twins
end
end Aperture101.Motion.Nimbus
