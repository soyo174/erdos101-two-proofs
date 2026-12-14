import ApertureNimbusPort101
import ApertureNimbusReceipt101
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
open Metric
include r p μ conv

omit [CompactSpace L] in
theorem Roll.compact_estimate {F : Set (Hub L Q)} (cf : IsClosed F)
    {U : Set L} (cu : IsClosed U) (b : ℝ≥0∞) (bp : b ≠ 0) (bf : b ≠ ∞) :
    (μ:Measure (Twin L Q)) {t | home t∈F ∧ tag t∈U} ≤
      b * (μ:Measure (Twin L Q)) {t | home t∈F} +
      b⁻¹ * (μ:Measure (Twin L Q)) {t | home t∈F ∧ tag t∈U ∧ mate t∈U} := by
  have bi : b⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr bp
  have h := close_weak (μ : Measure (Twin L Q)) home home_cont cf
  have g := close_three (μ : Measure (Twin L Q)) home home_cont cf tag mate tag_cont mate_cont cu
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((ENNReal.Tendsto.const_mul h
    (a:=b) (Or.inr bf)).add (ENNReal.Tendsto.const_mul g (a:=b⁻¹) (Or.inr bi)))
  apply Eventually.of_forall
  intro i
  let O := thickening (margin i) F
  let P := thickening (margin i) U
  let H := cthickening (margin i) F
  let J := cthickening (margin i) U
  have oo : IsOpen O := isOpen_thickening
  have pp : IsOpen P := isOpen_thickening
  have hh : IsClosed H := isClosed_cthickening
  have jj : IsClosed J := isClosed_cthickening
  have ou : IsOpen {t : Twin L Q | home t∈O ∧ tag t∈P} :=
    (oo.preimage home_cont).inter (pp.preimage tag_cont)
  have ce : IsClosed {t : Twin L Q | home t∈H} :=
    hh.preimage home_cont
  have cz : IsClosed {t : Twin L Q | home t∈H ∧ tag t∈J ∧ mate t∈J} :=
    ce.inter ((jj.preimage tag_cont).inter (jj.preimage mate_cont))
  refine le_trans (measure_mono ?_) (weak_charge conv bf bi ou ce cz ?_)
  · exact fun t ht => ⟨self_subset_thickening (margin_pos i) _ ht.1,
      self_subset_thickening (margin_pos i) _ ht.2⟩
  filter_upwards [(eventual_iff _).mpr (p.large 1),(eventual_iff _).mpr r.free,
    r.large.eventually (eventually_ge_atTop 1)] with n s good k
  have so : MeasurableSet O := isOpen_thickening.measurableSet
  have po : MeasurableSet P := isOpen_thickening.measurableSet
  refine (batch_square (cs:=r.cs n) (f n) (r.qs n)
    (fun c hc => k.trans (good.1.sizes c hc).1)
    (paid_nonempty s good.1) so po b bp bf).trans ?_
  have su : O ⊆ H := thickening_subset_cthickening _ _
  have sv : P ⊆ J := thickening_subset_cthickening _ _
  refine add_le_add (mul_le_mul_right (measure_mono ?_) _) (mul_le_mul_right (measure_mono ?_) _)
  · exact fun _ e => su e
  exact fun _ e => ⟨su e.1,sv e.2.1,sv e.2.2⟩

theorem Roll.jensen (F : Set (Hub L Q)) (mf : MeasurableSet F)
    (U : Set L) (cu : IsCompact U) (c : ℝ) (cp : 0 < c) :
    (μ:Measure (Twin L Q)) {t | home t∈F ∧ tag t∈U} ≤
      ENNReal.ofReal c * (μ:Measure (Twin L Q)) {t | home t∈F} +
      (ENNReal.ofReal c)⁻¹ * (μ:Measure (Twin L Q)) {t | home t∈F ∧ tag t∈U ∧ mate t∈U} := by
  have m : MeasurableSet {t : Twin L Q | home t∈F ∧ tag t∈U} :=
    (home_meas mf).inter (tag_meas cu.measurableSet)
  rw [m.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun H => iSup_le fun sub => iSup_le fun hc => ?_
  have kh := hc.isCompact.image (home_cont (L:=L) (Q:=Q))
  have mem : home '' H ⊆ F := by rintro _ ⟨t,ht,rfl⟩; exact (sub ht).1
  refine le_trans (measure_mono ?_)
    ((r.compact_estimate p μ conv kh.isClosed cu.isClosed _
      (ENNReal.ofReal_pos.mpr cp).ne' ENNReal.ofReal_ne_top).trans ?_)
  · exact fun t ht => ⟨Set.mem_image_of_mem home ht,(sub ht).2⟩
  refine add_le_add (mul_le_mul_right (measure_mono ?_) _) (mul_le_mul_right (measure_mono ?_) _)
  · exact fun _ e => mem e
  exact fun _ e => ⟨mem e.1,e.2⟩

end
end Aperture101.Motion.Nimbus
