import EscapePort101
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

omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] in
theorem choose_coeff (K : Kernel Pt Y) [IsFiniteKernel K] (m : Measure Pt)
    (F : C(Y,E →L[ℝ] ℝ)) (U : C(Y,ℝ))
    (h : ∀ᵐ z ∂m, Spans (K z) F ∧ ∃ e, ∀ᵐ y ∂K z, F y e = U y) :
    ∃ G : Pt → E, Measurable G ∧ ∀ᵐ z ∂m, ∀ᵐ y ∂K z, F y (G z) = U y := by
  classical
  obtain ⟨N,sub,mN,nN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have good (z : Pt) (hz : z ∈ Nᶜ) :
      Spans (K z) F ∧ ∃ e, ∀ᵐ y ∂K z, F y e = U y := by_contra fun k => hz (sub k)
  let S := {p : Pt × E | p.1 ∈ Nᶜ ∧ ∀ᵐ y ∂K p.1, F y p.2 = U y}
  let B := {w : (Pt × E) × Y | ¬ F w.2 w.1.2 = U w.2}
  have mB : MeasurableSet B := by
    have f : Continuous (fun w : (Pt × E) × Y => F w.2 w.1.2) := by fun_prop
    exact (measurableSet_eq_fun f.measurable (U.continuous.measurable.comp measurable_snd)).compl
  have mS : MeasurableSet S := by
    have k := Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) mB
    simp only [S,ae_iff]
    exact (mN.compl.preimage measurable_fst).inter (measurableSet_eq_fun k measurable_const)
  have : StandardBorelSpace S := mS.standardBorel
  let π : S → Pt := fun v => v.val.1
  let R : S → E := fun v => v.val.2
  have inj : Function.Injective π := by
    rintro ⟨⟨z,u⟩,hz,hu⟩ ⟨⟨w,v⟩,hw,hv⟩ rfl'
    change z = w at rfl'
    subst w
    have e : u = v := by
      apply sub_eq_zero.mp
      apply (good z hz).1
      filter_upwards [hu,hv] with y a b
      rw [map_sub,a,b,sub_self]
    subst v
    rfl
  have emb := (show Measurable π from measurable_subtype_coe.fst).measurableEmbedding inj
  let G : Pt → E := Function.extend π R 0
  refine ⟨G, emb.measurable_extend measurable_subtype_coe.snd measurable_const,?_⟩
  have hn : ∀ᵐ z ∂m, z ∈ Nᶜ := by simpa [ae_iff] using nN
  filter_upwards [hn] with z hz
  obtain ⟨e,he⟩ := (good z hz).2
  have k : G z = e := inj.extend_apply R 0 ⟨(z,e),hz,he⟩
  rwa [k]

theorem pool_pull {p : Pt × Y → Prop}
    (mp : MeasurableSet {q | p q})
    (h : ∀ᵐ z ∂L.μ.map L.Γ, ∀ᵐ y ∂L.labels z, p (z,y)) :
    ∀ᵐ i ∂L.μ, p (L.Γ i,i.1) := by
  let S := {z | ∀ᵐ y ∂L.labels z, p (z,y)}
  have mS : MeasurableSet S := by
    simp only [S,ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
      (κ := L.labels) mp.compl) measurable_const
  have q : ∀ᵐ w ∂volume ⊗ₘ L.labels, w.1 ∈ S → p w := by
    refine Measure.ae_compProd_of_ae_ae ?_ (ae_of_all _ fun z => ?_)
    · exact (mS.preimage measurable_fst).compl.union mp |>.congr
        (by ext x; simp [imp_iff_not_or])
    · by_cases hz : z ∈ S
      · exact (show ∀ᵐ y ∂L.labels z, p (z,y) from hz).mono (fun y a _ => a)
      · exact ae_of_all _ fun _ e => (hz e).elim
  rw [L.labels_push] at q
  filter_upwards [ae_of_ae_map (L.gm.prodMk measurable_fst).aemeasurable q,
    ae_of_ae_map L.gm.aemeasurable h] with i k s
  exact k s
end Mom101.Escape.Jet
