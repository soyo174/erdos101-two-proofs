import ApertureNimbusBound101
import ApertureNimbusRoll101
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
variable (r: Roll A ss tt f X W G) (p : Panel A ss tt f X Y W x y R d D)
    (μ : ProbabilityMeasure (Twin L Q))
    (conv : Tendsto (fun n => batch (f n) (r.qs n) (r.cs n)) (asFilter A) (𝓝 μ))
include r p μ conv

theorem Roll.receipt (u : Season A ss tt f) :
    ((μ : Measure (Twin L Q)).map pair).withDensity
      (fun v => ENNReal.ofReal |x v.2-x v.1|) ≤
      (r.B:ℝ≥0∞)^2 • (u.ν : Measure L).prod (u.ν : Measure L) := by
  let gap := fun v : L × L => |x v.2 - x v.1|
  have gp : Continuous gap := by unfold gap; fun_prop
  have : IsFiniteMeasure ((r.B:ℝ≥0∞)^2 • (u.ν : Measure L).prod (u.ν : Measure L)) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    finiteness
  refine test_bound fun g cg ng => ?_
  rw [lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ gp.measurable.ennreal_ofReal cg.measurable.ennreal_ofReal]
  change (∫⁻ v, ENNReal.ofReal (gap v) * ENNReal.ofReal (g v) ∂(μ:Measure (Twin L Q)).map pair) ≤ _
  have np (v) : 0 ≤ gap v := abs_nonneg _
  simp_rw [← ENNReal.ofReal_mul (np _)]
  apply test_up gap g gp np cg ng
  intro a ap
  let G' := fun t : Twin L Q => max (gap (pair t)-a) 0 * g (pair t)
  have gt : Continuous (fun v => max (gap v-a) 0 * g v) := by fun_prop
  rw [lintegral_map gt.measurable.ennreal_ofReal pair_meas,←ProbabilityMeasure.toMeasure_prod]
  have cv := test_tendsto conv G' (gt.comp pair_cont)
    (fun _ => mul_nonneg (le_max_right _ _) (ng _))
  have h : Tendsto (fun n => (empirical (ss n) (f n)).prod (empirical (ss n) (f n)))
      (asFilter A) (𝓝 (u.ν.prod u.ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (u.labels.prodMk_nhds u.labels)
  refine le_of_tendsto_of_tendsto cv
    (ENNReal.Tendsto.const_mul (test_tendsto h g cg ng) (Or.inr (by finiteness))) ?_
  obtain ⟨N,large⟩ := exists_nat_gt a⁻¹
  filter_upwards [(eventual_iff _).mpr r.free, (eventual_iff _).mpr p.labels,
    (eventual_iff _).mpr p.gauge, (eventual_iff _).mpr (p.large 1),
    r.large.eventually (eventually_ge_atTop N),r.large.eventually (eventually_ge_atTop 1)]
    with n good labels raw sp big mp
  have au : 1 ≤ (r.k n : ℝ) * a := by
    rw [←div_le_iff₀ ap, one_div]
    exact large.le.trans (by exact_mod_cast big)
  exact paid_test good.1 sp mp (fun _ e => in_sheet raw.raw e .A) (f n) (r.qs n)
    x x.continuous.measurable (fun i hi => (labels i hi).1) a ap au g cg.measurable ng

end
end Aperture101.Motion.Nimbus
