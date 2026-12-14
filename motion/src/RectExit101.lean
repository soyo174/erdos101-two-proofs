import RectLocal101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}


namespace Pool
open Mom101.Escape
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  (L : Pool A Φ)

/-- Conditional law of the labels before speed weighting, against
planar Lebesgue measure. -/
def labels : Kernel Pt A := L.fiber.β.map Prod.fst

instance : IsFiniteKernel L.labels := by unfold labels; infer_instance

theorem labels_apply (z : Pt) : L.labels z = (L.fiber.β z).map Prod.fst :=
  Kernel.map_apply _ measurable_fst _

theorem labels_mass (z : Pt) : (L.labels z).real univ ≤ L.K := by
  rw [labels_apply,Measure.real,Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ]
  exact L.spatial.choose_spec.2.1 z

theorem labels_push :
    volume ⊗ₘ L.labels = L.μ.map (fun i => (L.Γ i,i.1)) := by
  let b : Pt × L.Tag → Pt × A := fun p => (p.1,p.2.1)
  have mb : Measurable b := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h : volume ⊗ₘ L.labels = (volume ⊗ₘ L.fiber.β).map b := by
    ext s hs
    rw [Measure.compProd_apply hs,Measure.map_apply mb hs,Measure.compProd_apply (mb hs)]
    refine lintegral_congr fun x => ?_
    have ms : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
    rw [L.labels_apply,Measure.map_apply measurable_fst ms]
    rfl
  rw [h,← L.fiber.push,Measure.map_map mb (L.fiber.meas.prodMk L.fiber.tag)]
  change ((law L.ν).withDensity (fun i => ENNReal.ofReal (L.clock.choose i))).map
    (fun i => (L.Γ i,i.1)) = _
  rw [L.clock.choose_spec.2.2]

theorem unweight (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) :
    ∀ᵐ z ∂L.μ.map L.Γ, L.physical.base z ≪ L.labels z ∧
      L.labels z ≪ L.physical.base z := by
  have ac : L.μ.map L.Γ ≪ volume :=
    (Measure.absolutelyContinuous_of_le L.bound).trans Measure.smul_absolutelyContinuous
  have base := marks L.fiber (L.retained nz)
  filter_upwards [ac.ae_le base] with z hz
  let f := fun j => ENNReal.ofReal ‖L.physical.V j‖
  have mf : Measurable f := L.physical.V.continuous.norm.measurable.ennreal_ofReal
  rw [L.labels_apply]
  refine ⟨(withDensity_absolutelyContinuous _ f).map measurable_fst,?_⟩
  apply Measure.AbsolutelyContinuous.map _ measurable_fst
  apply Measure.AbsolutelyContinuous.mk
  intro s _ h
  rw [withDensity_apply_eq_zero' mf.aemeasurable] at h
  refine le_bot_iff.mp ((measure_mono_ae ?_).trans h.le)
  filter_upwards [hz] with j hj
  obtain ⟨i,e,_,rfl⟩ := hj
  exact fun t => ⟨ENNReal.ofReal_ne_zero_iff.mpr (norm_pos_iff.mpr e),t⟩

/-- Two exits for the original equation with unweighted conditional
labels. No inverse, choice of representatives, or moving fit data
are supplied by the caller. -/
theorem exits
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0)
    (ch : ∀ᵐ i ∂L.μ, Nonempty (Chart Φ (L.Γ i)))
    (my : Measurable L.y)
    (F : C(A,W →L[ℝ] ℝ)) (U V : C(A,ℝ)) (G : Pt → W) (mg : Measurable G)
    (equation : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1) :
    ∀ᵐ z ∂L.μ.map L.Γ,
      (∀ t : ℝ, L.labels z {i | L.x i = t} = 0) →
      Spans (L.labels z) F →
      ∀ (S : Submodule ℝ C(Pt,W)) [FiniteDimensional ℝ S],
      Stable (S : Set C(Pt,W)) →
      (∀ P ∈ S, ∀ a t, F a (P (move (L.x a) (L.y a) t)) =
        F a (P (move (L.x a) (L.y a) 0))) →
      (∀ {D : Set Pt}, Convex ℝ D → IsOpen D → ∀ f : Pt → W, ContDiff ℝ (2:ℕ) f →
        PDE D (L.labels z) (fun a => axis (L.x a)) F U 0 f → ∃ q ∈ S, EqOn f q D) →
      (∃ B : Pt →L[ℝ] W, ∀ᵐ a ∂L.labels z, F a (B (axis (L.x a))) = U a) ∧
        (U = 0 → ∃ P ∈ S, 0 < L.μ {i | G (L.Γ i) =
          P (move (L.x i.1) (L.y i.1) (L.s i.1 i.2))}) := by
  obtain ⟨ψ,mp,hp⟩ := L.inverse ch
  let E : Equation L W := ⟨F,U,V,G,ψ,mg,mp,my,hp,equation⟩
  have h : ∀ᵐ z ∂L.μ.map L.Γ, Nonempty (Chart Φ z) := by
    filter_upwards [witnesses L.μ L.gm ch] with z hz
    obtain ⟨_,t,rfl⟩ := hz
    exact t
  filter_upwards [h,L.unweight nz,local_transport E] with z chart pair use
  intro dif sp S fS stable along ker
  obtain ⟨⟨B,e⟩,branch⟩ := use chart (fun t => pair.1 (dif t))
    (fun w e => sp w (pair.2.ae_le e)) S stable along
    (fun cv op f df pde => ker cv op _ df (pair.2.ae_le pde))
  exact ⟨⟨B,pair.2.ae_le e⟩,branch⟩

end Pool
end Sight
end
end Rect101.Shift.Cut
