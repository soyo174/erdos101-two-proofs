import TwinHahn101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
namespace Twins

variable {X H : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompactSpace X]
    [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [CompactSpace H]

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma tube (g : H × X → ℝ) (cg : Continuous g) (β : Measure H) [IsFiniteMeasure β]
    (x : X) (n : β {h | g (h,x) = 0} = 0) {ε : ℝ} (ep : 0 < ε) :
    ∃ F : Set H, IsCompact F ∧ (β F).toReal < ε ∧
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, ∀ h, g (h,y) = 0 → h ∈ F := by
  let S := {h | g (h,x) = 0}
  have c : IsClosed S :=
    isClosed_eq (cg.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨T,sub,to',small⟩ := S.exists_isOpen_lt_of_lt (μ := β) (ENNReal.ofReal ε)
    (n.trans_lt (ENNReal.ofReal_pos.mpr ep))
  obtain ⟨W,ow,sw,wt⟩ := normal_exists_closure_subset c to' sub
  have ne : Wᶜ ×ˢ {x} ⊆ {p | g p ≠ 0} := by
    rintro ⟨h,a⟩ ⟨out,ae⟩ eq
    change a = x at ae
    subst a
    exact out (sw eq)
  obtain ⟨V,O,_,oo,away,inside,ok⟩ := generalized_tube_lemma ow.isClosed_compl.isCompact
    isCompact_singleton (isOpen_ne_fun cg continuous_const) ne
  have lt := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
    ((measure_mono wt).trans_lt small)
  refine ⟨closure W, isClosed_closure.isCompact, ?_, O, oo, inside rfl, ?_⟩
  · rwa [ENNReal.toReal_ofReal ep.le] at lt
  · intro y inO h eq
    by_contra no
    exact ok (show (h,y) ∈ V ×ˢ O from ⟨away (fun hw => no (subset_closure hw)),inO⟩) eq

lemma pinch {a b s K : ℝ≥0∞} {C : ℝ} (cp : 0 < C)
    (af : a ≠ ∞) (bf : b ≠ ∞) (sf : s ≠ ∞) (kf : K ≠ ∞) (ap : 0 < a)
    (sBound : s ≤ ENNReal.ofReal C * a)
    (bSmall : b.toReal < 1 / (K.toReal * C ^ 2 + 1)^2)
    (pay : ∀ c : ℝ, 0 < c → a ≤ ENNReal.ofReal c * b +
      (ENNReal.ofReal c)⁻¹ * (K * (s * s))) : False := by
  let D := K.toReal * C ^ 2 + 1
  have dp : 0 < D := by unfold D; positivity
  have x := ENNReal.toReal_pos ap.ne' af
  let w := D * a.toReal
  have wp : 0 < w := mul_pos dp x
  have k : ENNReal.ofReal w ≠ 0 := (ENNReal.ofReal_pos.mpr wp).ne'
  have fin : ENNReal.ofReal w * b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top bf
  have fin' : (ENNReal.ofReal w)⁻¹ * (K * (s * s)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr k)
      (ENNReal.mul_ne_top kf (ENNReal.mul_ne_top sf sf))
  have p := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,fin'⟩) (pay w wp)
  rw [ENNReal.toReal_add fin fin'] at p
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal wp.le] at p
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top af) sBound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal cp.le] at q
  have g := mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self ENNReal.toReal_nonneg q) K.toReal_nonneg
  have v := mul_le_mul_of_nonneg_left p wp.le
  rw [mul_add,← mul_assoc w w⁻¹, mul_inv_cancel₀ wp.ne',one_mul] at v
  have m : b.toReal * D^2 < 1 := (lt_div_iff₀ (sq_pos_of_pos dp)).mp bSmall
  have j := mul_lt_mul_of_pos_right m (sq_pos_of_pos x)
  have E : D * a.toReal^2 = K.toReal * ((C*a.toReal)*(C*a.toReal)) + a.toReal^2 :=
    by unfold D; ring
  unfold w at v
  linarith only [j,v,g,E]

end Twins
end
end Aperture101.Motion.Nimbus
