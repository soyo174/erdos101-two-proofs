import MomentRead101
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace Mom101
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]


lemma first_indicator (ρ : Measure (X × X)) [IsFiniteMeasure ρ]
    {s : Set X} (hs : MeasurableSet s) (f g : Test X) :
    |(∫ p in Prod.fst ⁻¹' s, g p.2 ∂ρ) - ∫ p, (tensor f g) p ∂ρ| ≤
      (∫ x, ‖s.indicator (fun _ => (1:ℝ)) x - f x‖ ∂ρ.map Prod.fst) * ‖g‖ := by
  let a := s.indicator (fun _ => (1:ℝ))
  have ma : Measurable a := measurable_const.indicator hs
  have h : Bdd ρ ‖g‖ (fun p => g p.2) :=
    ⟨(g.continuous.comp continuous_snd).aestronglyMeasurable,
      Eventually.of_forall fun p => g.norm_coe_le_norm p.2⟩
  have ha : Integrable (fun p => a p.1) ρ :=
    (integrable_map_measure ma.aestronglyMeasurable measurable_fst.aemeasurable).mp
      ((integrable_const 1).indicator hs)
  have hb : Integrable (fun p => f p.1) ρ :=
    (integrable_map_measure f.continuous.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (cint _ f)
  rw [integral_map (f := fun x => ‖s.indicator (fun _ => (1:ℝ)) x - f x‖)
      measurable_fst.aemeasurable (ma.sub f.continuous.measurable).norm.aestronglyMeasurable,
    ← integral_indicator (measurable_fst hs)]
  have t : (Prod.fst ⁻¹' s).indicator (fun p : X × X => g p.2) =
      (fun p => a p.1 * g p.2) := by
    ext p
    by_cases e : p.1 ∈ s <;> simp [a, Set.indicator, e]
  rw [t]
  exact h.norm_err ha hb

/-- Product tests determine the full measure. No tensor-product algebra
or hidden signed measure is needed. -/
theorem tensor_ext (ρ σ : Measure (X × X)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ f g : Test X, (∫ p, (tensor f g) p ∂ρ) = ∫ p, (tensor f g) p ∂σ) :
    ρ = σ := by
  apply Measure.ext_prod
  intro s t hs ht
  let A : Set (X × X) := Prod.fst ⁻¹' s
  have e : (ρ.restrict A).map Prod.snd = (σ.restrict A).map Prod.snd := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro b
    let g := b.toContinuousMap
    rw [integral_map measurable_snd.aemeasurable b.continuous.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable b.continuous.aestronglyMeasurable]
    suffices |(∫ p in A, g p.2 ∂ρ) - ∫ p in A, g p.2 ∂σ| ≤ 0 from
      sub_eq_zero.mp (abs_nonpos_iff.mp this)
    apply le_of_forall_pos_le_add
    intro ε he
    let a := s.indicator (fun _ => (1:ℝ))
    let τ := ρ.map Prod.fst + σ.map Prod.fst
    have ha : Integrable a τ := (integrable_const _).indicator hs
    have pos : 0 < ‖g‖ + 1 := by linarith [norm_nonneg g]
    obtain ⟨r,hr,ir⟩ := ha.exists_boundedContinuous_integral_sub_le
      (div_pos (show 0 < ε/2 by linarith) pos)
    let f := r.toContinuousMap
    have bd (ν : Measure (X × X)) [IsFiniteMeasure ν] (w : ν.map Prod.fst ≤ τ) :
        |(∫ p in A, g p.2 ∂ν) - ∫ p, (tensor f g) p ∂ν| ≤ ε/2 := by
      apply (first_indicator ν hs f g).trans
      have b₁ := integral_mono_measure w (Eventually.of_forall fun x => norm_nonneg _)
        (ha.sub' ir).norm
      have b₂ := (le_div_iff₀ pos).mp hr
      exact (mul_le_mul b₁ (show ‖g‖ ≤ ‖g‖ + 1 by linarith)
        (norm_nonneg _) (integral_nonneg fun x => norm_nonneg _)).trans b₂
    have hr₁ := bd ρ (Measure.le_add_right le_rfl)
    have hr₂ := bd σ (Measure.le_add_left le_rfl)
    rw [h f g] at hr₁
    rw [abs_sub_comm] at hr₂
    exact (abs_sub_le _ (∫ p, tensor f g p ∂σ) _).trans (by linarith only [hr₁,hr₂])
  have h' := congrArg (fun ν : Measure X => ν t) e
  simp only [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht),
    Set.inter_comm _ A] at h'
  exact h'

theorem Frame.identify (R : Frame X) (ρ : Measure (X × X)) (β : Measure X)
    [IsFiniteMeasure ρ] [IsFiniteMeasure β]
    (hρ : ∀ᵐ p ∂ρ, R.det p ≠ 0) (hβ : ∀ᵐ p ∂β.prod β, R.det p ≠ 0)
    (hid : ∀ f g : Test X, (∫ p, (R.det * tensor f g) p ∂ρ) =
      ∫ p, (R.det * tensor f g) p ∂β.prod β) :
    ρ = β.prod β := tensor_ext ρ (β.prod β) (R.fiber ρ (β.prod β) hρ hβ hid)

end Mom101
