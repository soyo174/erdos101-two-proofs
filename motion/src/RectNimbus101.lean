import RectCompensate101
import ApertureNimbusDust101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open Rect101.Shift.Cut.Sight
noncomputable section

private theorem lift_test {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (μ ν : Kernel Plane Y)
    [IsFiniteKernel μ] [IsFiniteKernel ν] (B : ℝ≥0∞) (bf : B ≠ ∞)
    (h : volume ⊗ₘ μ ≤ B • (volume ⊗ₘ ν)) :
    ∀ᵐ z ∂volume, μ z ≤ B • ν z := by
  let diag : Y → Y × Y := fun y => (y,y)
  have md : Measurable diag := measurable_id.prodMk measurable_id
  have fin (z : Plane) : IsFiniteMeasure (B • ν z) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top bf.lt_top (measure_lt_top _ _)
  have tt (T : Set Y) (mt : MeasurableSet T) : ∀ᵐ z ∂volume, μ z T ≤ B * ν z T := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_coe mt)
    intro s ms _
    rw [lintegral_const_mul _ (ν.measurable_coe mt),← Measure.compProd_apply_prod ms mt,
      ← Measure.compProd_apply_prod ms mt]
    exact Measure.le_iff'.mp h (s ×ˢ T)
  have ds := Cloud.rectangle_tests (volume : Measure Plane)
    (fun z => (μ z).map diag) (fun z => (B • ν z).map diag)
    (fun s t ms mt => by
      filter_upwards [tt _ (md (ms.prod mt))] with z hz
      rwa [Measure.map_apply md (ms.prod mt),Measure.map_apply md (ms.prod mt),
        Measure.smul_apply,smul_eq_mul])
  filter_upwards [ds] with z hz
  apply Measure.le_iff.mpr
  intro s ms
  have a := Measure.le_iff'.mp hz (s ×ˢ univ)
  rwa [Measure.map_apply md (ms.prod MeasurableSet.univ),Measure.map_apply md (ms.prod MeasurableSet.univ),
    show diag ⁻¹' (s ×ˢ univ) = s by ext; simp [diag]] at a

private theorem lift_bound {Y : Type} [MeasurableSpace Y] (ρ : Kernel Plane Y) [IsFiniteKernel ρ] :
    (volume ⊗ₘ ρ).fst ≤ ρ.bound • volume := by
  apply Measure.le_iff.mpr
  intro s ms
  rw [Measure.fst,Measure.map_apply measurable_fst ms,
    show (Prod.fst : Plane × Y → Plane) ⁻¹' s = s ×ˢ univ by ext; simp,
    Measure.compProd_apply_prod ms MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,
    ←setLIntegral_const]
  exact lintegral_mono (fun i => ρ.measure_le_bound i _)

private theorem lift_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (mf : Measurable f)
    {z : X → Plane} (mz : Measurable z) (k : Kernel Plane X) [IsFiniteKernel k]
    (raw : volume ⊗ₘ k = μ.map (fun t => (z t,t))) :
    volume ⊗ₘ (k.map f) = μ.map (fun t => (z t,f t)) := by
  let F (t : Plane × X) := (t.1,f t.2)
  have m : Measurable F := measurable_fst.prodMk (mf.comp measurable_snd)
  have h : volume ⊗ₘ (k.map f) = (volume ⊗ₘ k).map F := by
    ext s ms
    rw [Measure.map_apply m ms,Measure.compProd_apply (m ms),Measure.compProd_apply ms]
    exact lintegral_congr (fun u => Kernel.map_apply' k mf u (measurable_prodMk_left ms))
  rw [h,raw,Measure.map_map m (show Measurable (fun t => (z t,t)) from mz.prodMk measurable_id)]
  rfl

variable {L Q : Type} [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
    [Nonempty L] [CompactSpace L] [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Nonempty Q]

theorem twin_gate (C : Cloud L) (μ : Measure (Twin L Q)) [IsFiniteMeasure μ]
    (γ : Measure (Row L)) [IsFiniteMeasure γ] (B B' : ℝ≥0∞) (bf : B ≠ ∞) (bf' : B' ≠ ∞)
    (h : μ.map front ≤ B • γ)
    (eq : ∀ᵐ t ∂μ, C.point (pair t) = C.point (front t 0,front t 1))
    (hch : ∀ᵐ z ∂γ.map (fun w => C.rank (C.point (w 0,w 1))), Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank z))
    (clean : ∀ᵐ i ∂μ.map pair, C.x i.1 ≠ C.x i.2)
    (paid : (μ.map pair).withDensity (fun v => ENNReal.ofReal |C.x v.2-C.x v.1|) ≤
      B' • C.ν.prod C.ν)
    (ρ : Kernel Plane (Row L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = γ.map (fun w => (C.rank (C.point (w 0,w 1)),w))) :
    ∃ κ : Kernel Plane (Twin L Q), IsFiniteKernel κ ∧
      volume ⊗ₘ κ = μ.map (fun t => (C.rank (C.point (front t 0,front t 1)),t)) ∧
      ∀ᵐ a ∂volume, κ a ≠ 0 →
        (κ a).map front ≪ ρ a ∧
        (∃ σ : Measure L, IsFiniteMeasure σ ∧ (κ a).map pair ≤ σ.prod σ) ∧
        ∃ p : Plane, ∀ᵐ t ∂κ a, C.point (front t 0,front t 1) = p := by
  let z (w : Row L) := C.rank (C.point (w 0,w 1))
  let Z (t : Twin L Q) := z (front t)
  let W (t : Twin L Q) := (Z t,t)
  have mz : Measurable z := C.mf.comp (C.mp.comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
  have mZ : Measurable Z := mz.comp front_meas
  have mW : Measurable W := mZ.prodMk measurable_id
  have g : μ.map Z ≤ B • γ.map z := by
    have k := Measure.map_mono h mz
    rw [Measure.map_smul,Measure.map_map mz front_meas] at k
    exact k
  have b : (μ.map W).fst ≤ ENNReal.ofReal (B * ρ.bound).toReal • volume := by
    have m := lift_bound ρ
    rw [raw,Measure.fst_map_prodMk (Y:=fun x => x) measurable_id] at m
    have bd : B*ρ.bound ≠ ∞ := ENNReal.mul_ne_top bf ρ.bound_ne_top
    rw [ENNReal.ofReal_toReal bd,show (μ.map W).fst = μ.map Z from
      Measure.fst_map_prodMk (Y:=fun x => x) measurable_id,← smul_smul]
    exact g.trans (Measure.le_iff.mpr fun s _ => by
      rw [Measure.smul_apply,Measure.smul_apply]
      exact mul_le_mul_right (Measure.le_iff'.mp m s) B)
  obtain ⟨κ,fi,_,gate⟩ := Rect101.Shift.Cut.overArea _ ENNReal.toReal_nonneg b
  refine ⟨κ,fi,gate,?_⟩
  have fraw : volume ⊗ₘ (κ.map front) ≤ B • (volume ⊗ₘ ρ) := by
    have e : Measurable (fun t : Row L => (z t,t)) := mz.prodMk measurable_id
    have k := Measure.map_mono h e
    rw [Measure.map_smul,Measure.map_map e front_meas] at k
    rw [lift_map μ front_meas mZ κ gate,raw]
    exact k
  have hfront := lift_test _ _ B bf fraw
  have e : Measurable (fun i : L × L => (C.rank (C.point i),i)) :=
    (C.mf.comp C.mp).prodMk measurable_id
  have praw : volume ⊗ₘ (κ.map pair) =
      (μ.map pair).map (fun i => (C.rank (C.point i),i)) := by
    rw [lift_map μ pair_meas mZ κ gate,Measure.map_map e pair_meas]
    exact Measure.map_congr (eq.mono fun t et => Prod.ext (congrArg C.rank et.symm) rfl)
  have hpair := C.compensate _ B' bf' clean paid _ praw
  have ch : ∀ᵐ t ∂μ, Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank (Z t)) :=
    ae_of_ae_map mZ.aemeasurable
      (((Measure.absolutelyContinuous_of_le g).trans Measure.smul_absolutelyContinuous).ae_le hch)
  let : SecondCountableTopology Q := inferInstance
  have a := Rect101.Shift.Cut.witnesses μ mW ch
  rw [← gate] at a
  filter_upwards [hfront,hpair,Measure.ae_ae_of_ae_compProd a] with v hf hp hv
  intro nz
  have inst : (ae (κ v)).NeBot := ae_neBot.mpr nz
  obtain ⟨t,k,hk,et⟩ := hv.exists
  have cc : Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank v) := (show Z k = v from congrArg Prod.fst et) ▸ hk
  rw [Kernel.map_apply κ front_meas] at hf
  have p := hp cc
  rw [Kernel.map_apply κ pair_meas] at p
  refine ⟨(Measure.absolutelyContinuous_of_le hf).trans Measure.smul_absolutelyContinuous,p,
    cc.some.p,?_⟩
  filter_upwards [hv] with i hi
  obtain ⟨j,_,he⟩ := hi
  rw [←show j = i from congrArg Prod.snd he]
  exact anchor cc.some (congrArg Prod.fst he)

#print axioms twin_gate

end
end Aperture101.Motion.Nimbus
