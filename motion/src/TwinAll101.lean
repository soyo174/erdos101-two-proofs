import TwinAtom101
import TwinNet101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
noncomputable section

variable {L Q : Type} [MetricSpace L] [MeasurableSpace L] [BorelSpace L]
    [SecondCountableTopology L] [CompactSpace L]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [SecondCountableTopology Q] [CompactSpace Q]

open ProbabilityTheory Twins

private abbrev Pos := {r : ℝ // 0 < r}

private theorem extend_c {M X Y : ℝ≥0∞} (fx : X ≠ ∞) (fy : Y ≠ ∞)
    {d : ℕ → Pos} (hd : DenseRange d)
    (h : ∀ n, M ≤ ENNReal.ofReal (d n) * X + (ENNReal.ofReal (d n))⁻¹ * Y)
    (c : Pos) : M ≤ ENNReal.ofReal c * X + (ENNReal.ofReal c)⁻¹ * Y := by
  refine hd.induction_on (p := fun a =>
    M ≤ ENNReal.ofReal a * X + (ENNReal.ofReal a)⁻¹ * Y) c ?_ h
  have ic : Continuous (fun a : Pos => (ENNReal.ofReal a)⁻¹) := by
    have q : (fun a : Pos => (ENNReal.ofReal a)⁻¹) =
        fun a : Pos => ENNReal.ofReal ((a : ℝ)⁻¹) :=
      funext fun a => (ENNReal.ofReal_inv_of_pos a.property).symm
    rw [q]
    exact ENNReal.continuous_ofReal.comp (continuous_subtype_val.inv₀ fun a => a.property.ne')
  exact isClosed_le continuous_const
    (((ENNReal.continuous_mul_const fx).comp
       (ENNReal.continuous_ofReal.comp continuous_subtype_val)).add
        ((ENNReal.continuous_mul_const fy).comp ic))

theorem twin_all (κ : Kernel Plane (Twin L Q)) [IsFiniteKernel κ]
    (h : ∀ F : Set (Hub L Q), IsCompact F → ∀ U : Set L, IsCompact U →
      ∀ c : ℝ, 0 < c →
        ∀ᵐ z ∂volume, κ z {t | home t ∈ F ∧ tag t ∈ U} ≤ ENNReal.ofReal c * κ z {t | home t ∈ F} +
          (ENNReal.ofReal c)⁻¹ * κ z {t | tag t ∈ U ∧ mate t ∈ U}) :
    ∀ᵐ z ∂volume, ∀ F : Set (Hub L Q), IsCompact F → ∀ U : Set L, IsCompact U →
      ∀ c : ℝ, 0 < c →
        κ z {t | home t ∈ F ∧ tag t ∈ U} ≤ ENNReal.ofReal c * κ z {t | home t ∈ F} +
          (ENNReal.ofReal c)⁻¹ * κ z {t | tag t ∈ U ∧ mate t ∈ U} := by
  classical
  have : Countable ↥(countableBasis L) := countable_coe_iff.mpr (countable_countableBasis L)
  have : Countable ↥(countableBasis (Hub L Q)) :=
    countable_coe_iff.mpr (countable_countableBasis (Hub L Q))
  have : Nonempty Pos := ⟨⟨1,one_pos⟩⟩
  have hfull := ae_all_iff.mpr fun (a : Ix (Hub L Q)) =>
    ae_all_iff.mpr fun (b : Ix L) => ae_all_iff.mpr fun n : ℕ =>
      h (tile a) (tile_compact a) (tile b) (tile_compact b)
        (denseSeq Pos n) (denseSeq Pos n).property
  filter_upwards [hfull] with z hz F cf U cu c cp
  obtain ⟨u,su,tu⟩ := limitsize (κ z) tag_meas mate_meas U cu
  obtain ⟨v,sv,tv⟩ := limitsize (κ z) home_meas home_meas F cf
  simp only [and_self] at tv
  have lc := (ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := c))).tendsto (κ z {t | home t ∈ F})
  have rc := (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr cp).ne')).tendsto (κ z {t | tag t ∈ U ∧ mate t ∈ U})
  apply ge_of_tendsto' ((lc.comp tv).add (rc.comp tu))
  intro n
  exact le_trans (measure_mono (show {t : Twin L Q | home t ∈ F ∧ tag t ∈ U} ⊆
    {t | home t ∈ tile (v n) ∧ tag t ∈ tile (u n)} from
      fun t ht => ⟨sv n ht.1, su n ht.2⟩))
    (extend_c (measure_ne_top _ _) (measure_ne_top _ _) (denseRange_denseSeq Pos)
      (hz (v n) (u n)) ⟨c,cp⟩)

end
end Aperture101.Motion.Nimbus
