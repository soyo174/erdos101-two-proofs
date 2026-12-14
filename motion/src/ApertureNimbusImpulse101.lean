import ApertureNimbusJensen101
import ApertureNimbusFibre101
import RectCoincidence101
import PaletteEqual101
import PaletteJensen101
import TwinAll101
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
open ProbabilityTheory
open Burst.Meter (Cards)
variable {Q : Type} {J : Type}

theorem impulse (V : Type) : Impulse V := by
  intro L _ _ _ _ _ _ A ss tt f X Y W x y R d D p u C cν cx cy chart Q _ _ _ _ _ G cg ev ρ _ raw
  obtain ⟨r⟩ := ev.roll
  obtain ⟨μ,conv⟩ := limit_ultra A (fun n => batch (f n) (r.qs n) (r.cs n))
  have clean : ∀ᵐ v ∂ (μ:Measure (Twin L Q)).map pair,C.x v.1 ≠ C.x v.2 := by
    rw [cx]
    exact r.rare p μ conv
  have fee : ((μ:Measure (Twin L Q)).map pair).withDensity
      (fun i => ENNReal.ofReal |C.x i.2-C.x i.1|) ≤ (r.B:ℝ≥0∞)^2 • C.ν.prod C.ν := by
    rw [cν,cx]
    exact r.receipt p μ conv u
  have joint := r.coincidence p μ conv C cx cy cg clean
  obtain ⟨κ,finite,gate,dis⟩ := twin_gate C (μ:Measure (Twin L Q)) (u.γ:Measure (Row L))
    r.B ((r.B:ℝ≥0∞)^2) (ENNReal.natCast_ne_top _) (by finiteness)
    (r.marginal p μ conv u) (joint.mono fun _ e => e.1) chart clean fee ρ raw
  let Z : Hub L Q → Plane := fun h => C.rank (location x y h.1)
  have mz : Measurable Z := C.mf.comp ((location_continuous x y).measurable.comp measurable_fst)
  have step : volume ⊗ₘ κ =
      (μ:Measure (Twin L Q)).map (fun t => (Z (home t),t)) := by
    rw [gate]
    exact Measure.map_congr (joint.mono fun _ e =>
      Prod.ext (congrArg C.rank e.2.2.symm) rfl)
  have ms : Measurable (fun t : Twin L Q => (Z (home t),t)) :=
    (mz.comp home_meas).prodMk measurable_id
  have nz : (volume ⊗ₘ κ) univ ≠ 0 := by
    rw [step,Measure.map_apply ms MeasurableSet.univ]
    simp
  let P (t : Twin L Q) := G (home t).2 (C.point (front t 0,front t 1),tag t)
  have mp : Measurable P :=
    cg.measurable.comp ((measurable_snd.comp home_meas).prodMk
      ((C.mp.comp (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).comp front_meas)).prodMk
        tag_meas))
  have sig : ∀ᵐ q ∂volume ⊗ₘ κ, P q.2 = 0 := by
    rw [step]
    exact (ae_map_iff ms.aemeasurable (measurableSet_eq_fun
      (mp.comp measurable_snd) measurable_const)).mpr (joint.mono fun _ e => e.2.1)
  have test := twin_all κ (jensen_kernel Z mz (μ:Measure (Twin L Q)) κ step
    (r.jensen p μ conv))
  refine nonzero_field κ nz ?_
  filter_upwards [test,dis,Measure.ae_ae_of_ae_compProd sig] with z h support signal
  intro pos
  obtain ⟨a,b,c⟩ := support pos
  exact fibre_hit C cg (κ z) pos (ρ z) a b c signal h

end
end Aperture101.Motion.Nimbus
