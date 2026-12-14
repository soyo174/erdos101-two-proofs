import EscapeStatic101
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


omit [ProperSpace D] [BorelSpace D] [MeasurableSpace D] [CompactSpace Y]
     [Nonempty Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem Chart.null_of_diff {x : Y → ℝ} {β : Measure Y}
    (h : Chart x l P) (d : Diffuse β l P) (a : D) (nz : a ≠ 0) :
    β {v | l v a = 0} = 0 := by
  by_cases c : ∃ r : ℝ, a = r • P t
  · obtain ⟨r,rfl⟩ := c
    have ne : r ≠ 0 := fun e => nz (by rw [e, zero_smul])
    simp [h.last,ne]
  · exact d a c 0

theorem Chart.nohide {R : Cloud Y} (h : Chart R.x l P)
    (η : Measure (Y × Y)) (K : ℝ) (hk : R.K ≤ K)
    (pair : η ≤ ENNReal.ofReal K • R.ν.prod R.ν)
    (area : η.map (R.rank ∘ R.point) ≤ ENNReal.ofReal K • volume)
    (ch : ∀ᵐ i ∂η, Nonempty (Sight.Chart R.rank (R.rank (R.point i))))
    (κ : Kernel Pt Y) [IsFiniteKernel κ]
    (raw : volume ⊗ₘ κ = η.map (fun i => (R.rank (R.point i),i.1)))
    (flags : ∀ᵐ z ∂volume, Flags (κ z) R.x l)
    (clear : ∀ (a : D), a ≠ 0 → ∀ c : ℝ, R.ν {v | l v a = c * R.y v} = 0) :
    ∀ᵐ z ∂volume, ∀ (a : D), a ≠ 0 → κ z {v | l v a = 0} = 0 := by
  have ac : η.map (R.rank ∘ R.point) ≪ volume :=
    (Measure.absolutelyContinuous_of_le area).trans Measure.smul_absolutelyContinuous
  have diff : ∀ᵐ z ∂η.map (R.rank ∘ R.point), Diffuse (κ z) l P := by
    apply h.stop (ac.ae_le flags)
    intro f mf e kill ne
    obtain ⟨d,hd⟩ : ∃ d, e d ≠ 0 := by
      by_contra! all
      exact ne (by ext; exact all _)
    let V : C(Y,ℝ) := ⟨fun y => l y d,l.continuous.clm_apply continuous_const⟩
    have lay : Layer (R.rank ∘ R.point) Prod.fst (fun i => V i.1) η R.x l κ
        (fun _ => d) := ⟨raw,ae_of_all _ (fun _ => rfl),measurable_const,ac.ae_le flags⟩
    apply lay.trim (R.mf.comp R.mp) measurable_fst ac f mf e
    intro δ sub ρ fin b bl
    by_contra nz
    have : FiniteDimensional ℝ D := .of_locallyCompactSpace ℝ
    have : ProperSpace e.ker := FiniteDimensional.proper ℝ _
    obtain ⟨a,c,m⟩ := (h.lower kill).by_static δ nz K hk (sub.trans pair)
      ((Measure.map_mono sub (R.mf.comp R.mp)).trans area)
      ((Measure.absolutelyContinuous_of_le sub).ae_le ch) V b ρ bl rfl
    have k : d - a.val ≠ 0 := fun r => hd ((congrArg e (sub_eq_zero.mp r)).trans a.property)
    let S := {v | l v (d - a.val) = c * R.y v}
    have z : (R.ν.prod R.ν) (S ×ˢ univ) = 0 := by
      rw [Measure.prod_prod,show R.ν S = 0 from clear _ k c,zero_mul]
    apply m.ne'
    refine measure_mono_null (t := S ×ˢ univ) ?_
      (((Measure.absolutelyContinuous_of_le (sub.trans pair)).trans
        Measure.smul_absolutelyContinuous) z)
    intro i hi
    refine ⟨?_,mem_univ _⟩
    change l i.1 d = l i.1 a.val + c * R.y i.1 at hi
    change l i.1 (d - a.val) = c * R.y i.1
    rw [map_sub,hi,add_sub_cancel_left]
  have md : ∀ᵐ z ∂(volume ⊗ₘ κ).map Prod.fst, Diffuse (κ z) l P := by
    rw [raw,Measure.map_map measurable_fst (show Measurable (fun i => (R.rank (R.point i),i.1)) from
      (R.mf.comp R.mp).prodMk measurable_fst)]
    exact diff
  have joint := ae_of_ae_map measurable_fst.aemeasurable md
  filter_upwards [Measure.ae_ae_of_ae_compProd joint] with z hz
  by_cases nz : κ z = 0
  · simp [nz]
  have : (ae (κ z)).NeBot := ae_neBot.mpr nz
  obtain ⟨_,good⟩ := hz.exists
  exact h.null_of_diff good

end Mom101.Escape.Jet
