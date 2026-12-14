import ApertureNimbusDust101
import TwinAtom101
import RectNimbus101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i j : Fin 4}
variable {x y : C(L,ℝ)} {d : ℕ}
open Burst.Meter (facade trio)
open ProbabilityTheory
open Burst.Meter (Cards)
open Rect101.Shift.Cut.Sight (Chart)
variable [CompactSpace L] {Q : Type} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [Nonempty Q] {G : Q → Plane × L → ℝ}

omit [Nonempty L] [Nonempty Q] in
theorem fibre_hit (C : Cloud L) (cg : Continuous (Function.uncurry G))
    (κ : Measure (Twin L Q)) [IsFiniteMeasure κ] (nz : κ ≠ 0)
    (ρ : Measure (Row L)) (ac : κ.map front ≪ ρ)
    (pairing : ∃σ : Measure L, IsFiniteMeasure σ ∧ κ.map pair ≤ σ.prod σ)
    (loc : ∃p : Plane, ∀ᵐ t ∂κ, C.point (front t 0,front t 1) = p)
    (signal : ∀ᵐ t ∂κ, G (home t).2 (C.point (front t 0,front t 1),tag t) = 0)
    (test : ∀ F : Set (Hub L Q), IsCompact F → ∀ U : Set L, IsCompact U →
      ∀ c : ℝ, 0 < c →
        κ {t | home t ∈ F ∧ tag t ∈ U} ≤ ENNReal.ofReal c * κ {t | home t ∈ F} +
          (ENNReal.ofReal c)⁻¹ * κ {t | tag t ∈ U ∧ mate t ∈ U}) :
    ∃q : Q, 0 < ρ {w | G q (C.point (w 0,w 1),w 0) = 0} := by
  obtain ⟨σ,fin,fee⟩ := pairing
  obtain ⟨p,hit⟩ := loc
  let g : Hub L Q × L → ℝ := fun a => G a.1.2 (p,a.2)
  have gcont : Continuous g :=
    cg.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have gz : ∀ᵐ t ∂κ, g (home t,tag t) = 0 := by
    filter_upwards [hit,signal] with t ht hs
    rwa [ht] at hs
  obtain ⟨h,_,positive⟩ := twin_atom κ nz σ 1 ENNReal.one_ne_top (by simpa using fee)
    g gcont gz test univ (Eventually.of_forall fun _ => Set.mem_univ _)
  refine ⟨h.2, pos_iff_ne_zero.mpr ?_⟩
  intro zero
  have bad := ac zero
  have m : Measurable (fun w : Row L => G h.2 (C.point (w 0,w 1),w 0)) :=
    cg.measurable.comp (measurable_const.prodMk
      ((C.mp.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).prodMk
        (measurable_pi_apply 0)))
  rw [Measure.map_apply front_meas (measurableSet_eq_fun m measurable_const)] at bad
  apply not_le_of_gt positive
  rw [←bad]
  apply measure_mono_ae
  filter_upwards [hit] with t ht hmem
  change G h.2 (C.point (front t 0,front t 1),front t 0) = 0
  rw [ht]
  exact hmem

theorem nonzero_field {J : Type} [MeasurableSpace J]
    (κ : Kernel Plane J) [IsFiniteKernel κ] (nz : (volume ⊗ₘ κ) univ ≠ 0)
    {P : Plane → Prop} (pos : ∀ᵐ z ∂volume, κ z ≠ 0 → P z) : 0 < volume {z | P z} := by
  apply pos_iff_ne_zero.mpr
  intro zero
  have neg : ∀ᵐ z ∂volume, ¬P z := by rw [ae_iff]; simpa only [not_not] using zero
  apply nz
  rw [Measure.compProd_apply MeasurableSet.univ]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [pos,neg] with z hz np
  have eq : κ z = 0 := by_contra fun a => np (hz a)
  simp [eq]

end
end Aperture101.Motion.Nimbus
