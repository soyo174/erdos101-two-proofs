import EscapeProjective101
import RectPairs101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  {Φ : Pt → Pt} {L : Pool Y Φ} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} {F : C(Y,E →L[ℝ] ℝ)} {A : D →L[ℝ] Pt →L[ℝ] E}

open TopologicalSpace

omit [Nonempty Y] in
theorem kernel_unique {m : Measure Pt} [SigmaFinite m] {β β' : Kernel Pt Y}
    [IsFiniteKernel β] [IsFiniteKernel β'] (q : m ⊗ₘ β = m ⊗ₘ β') : β =ᵐ[m] β' := by
  have h (f : Y → ENNReal) (mf : Measurable f) :
      ∀ᵐ z ∂m, (∫⁻ y, f y ∂β z) = ∫⁻ y, f y ∂β' z := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mf.lintegral_kernel mf.lintegral_kernel ?_
    intro s ms _
    let w : Pt × Y → ENNReal := (Prod.fst ⁻¹' s).indicator (f ∘ Prod.snd)
    have mw : Measurable w := (mf.comp measurable_snd).indicator (ms.preimage measurable_fst)
    have k (K : Kernel Pt Y) [IsFiniteKernel K] :
        (∫⁻ p, w p ∂m ⊗ₘ K) = ∫⁻ z in s, ∫⁻ y, f y ∂K z ∂m := by
      rw [Measure.lintegral_compProd mw,←lintegral_indicator ms]
      refine lintegral_congr fun z => ?_
      by_cases e : z ∈ s <;> simp [w,e,Set.indicator]
    rw [←k β,←k β',q]
  have t (f : Test Y) : ∀ᵐ z ∂m, (∫ y, f y ∂β z) = ∫ y, f y ∂β' z := by
    filter_upwards [h _ f.continuous.measurable.ennreal_ofReal,
      h _ f.continuous.measurable.neg.ennreal_ofReal] with z h₁ h₂
    simp only [Pi.neg_apply] at h₂
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (cint _ f),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (cint _ f),h₁,h₂]
  filter_upwards [ae_all_iff.mpr (fun i => t (denseSeq (Test Y) i))] with z e
  exact test_eq _ _ e

/-- Intrinsic cloud version. Neither the pool nor a modified kernel, the
two rowwise coefficient lifts, quantile fits or homogeneous rigidity are
inputs. The law of first labels is specified by one area disintegration. -/
theorem Chart.cloud {R : Cloud Y} (h : Chart R.x l P)
    (η : Measure (Y × Y)) (mass : η ≠ 0) (K : ℝ) (hk : R.K ≤ K)
    (pair : η ≤ ENNReal.ofReal K • R.ν.prod R.ν)
    (area : η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ i ∂η, Nonempty (Sight.Chart R.rank (R.rank (R.point i))))
    (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂η, l i.1 (G (R.rank (R.point i))) = V i.1 - R.cross i * U i.1)
    (β : Kernel Pt Y) [IsFiniteKernel β]
    (raw : volume ⊗ₘ β = η.map (fun i => (R.rank (R.point i),i.1)))
    (good : ∀ᵐ z ∂η.map (R.rank ∘ R.point), Rows (β z) R.x l ∧ Diffuse (β z) l P) :
    ∃ (a b d : D) (u v c : ℝ), 0 < η {i |
      U i.1 = l i.1 a + u * R.y i.1 + R.x i.1 * (l i.1 d + c * R.y i.1) ∧
      V i.1 = l i.1 b + v * R.y i.1 + R.y i.1 * (l i.1 d + c * R.y i.1)} := by
  obtain ⟨T,J⟩ := R.asPool η K hk pair area
  have ac : η.map (R.rank ∘ R.point) ≪ volume :=
    (Measure.absolutelyContinuous_of_le area).trans Measure.smul_absolutelyContinuous
  have base : Chart T.x l P := by rw [J.label]; exact h
  have charts : ∀ᵐ i ∂T.μ, Nonempty (Sight.Chart R.rank (T.Γ i)) :=
    (J.ae (fun _ _ z => Nonempty (Sight.Chart R.rank z))).mpr ch
  have rows : ∀ᵐ z ∂T.μ.map T.Γ, Rows (T.labels z) T.x l ∧ Diffuse (T.labels z) l P := by
    rw [J.image,J.label]
    filter_upwards [ac.ae_le (kernel_unique (J.raw.trans raw.symm)),good] with z hz e
    rw [hz]; exact e
  obtain ⟨a,b,d,u,v,c,q⟩ := base.projective J.nz charts J.my U V G mg (J.lift l U V G eq)
    (J.retained mass) rows
  rw [J.label,J.ord] at q
  exact ⟨a,b,d,u,v,c,(J.positive (fun i _ _ =>
      U i = l i a + u * R.y i + R.x i * (l i d + c * R.y i) ∧
      V i = l i b + v * R.y i + R.y i * (l i d + c * R.y i))).mp q⟩
end Mom101.Escape.Jet
