import ApertureNimbusTints101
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
variable {J : Type} [Finite J]
  {B : ℕ} {θ α r : ℝ}

theorem stand_apart {K : J → Set Plane} (cp : ∀ k, IsCompact (K k))
    (dis : Pairwise (fun k l => Disjoint (K k) (K l))) :
    ∃ U : J → Set Plane, (∀ k, K k ⊆ U k) ∧ (∀ k, IsOpen (U k)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ k l a b, a ∈ U k → b ∈ U l → dist a b ≤ r → k = l := by
  have e : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k l : J, k ≠ l →
      Disjoint (Metric.thickening δ (K k)) (Metric.thickening δ (K l)) := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases ne : k ≠ l
    · obtain ⟨d,p,h⟩ := (dis ne).exists_thickenings (cp k) (cp l).isClosed
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)] with δ dl
      exact fun _ => h.mono (Metric.thickening_mono dl.le _) (Metric.thickening_mono dl.le _)
    exact Eventually.of_forall fun _ n => (ne n).elim
  obtain ⟨δ,q,c⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and e).exists
  refine ⟨fun k => Metric.thickening (δ/2) (K k), fun k =>
    Metric.self_subset_thickening (half_pos q) _, fun _ => Metric.isOpen_thickening,
    δ/2, half_pos q, ?_⟩
  intro k l a b ka lb close
  by_contra n
  refine Set.disjoint_left.mp (c k l n)
    (Metric.thickening_mono (half_lt_self q).le _ ka) ?_
  obtain ⟨z,zm,low⟩ := Metric.mem_thickening_iff.mp lb
  exact Metric.mem_thickening_iff.mpr
    ⟨z,zm,(dist_triangle a b z).trans_lt ((add_lt_add_of_le_of_lt close low).trans_eq (add_halves δ))⟩

omit [Nonempty L] in
theorem spray [CompactSpace L] (μ : Measure (Row L)) [IsFiniteMeasure μ]
    {π : Row L → Plane} (pc : Continuous π) (T : J → Set (Row L))
    {b : ℝ≥0∞} (upper : ∀ U : J → Set Plane, (∀ k, IsOpen (U k)) →
      ∀ r : ℝ, 0 < r →
      (∀ k l a c, a ∈ U k → c ∈ U l → dist a c ≤ r → k = l) →
      μ (colors π U T) ≤ b)
    (S : J → Set Plane) (ms : ∀ k, MeasurableSet (S k))
    (dis : Pairwise (fun k l => Disjoint (S k) (S l))) :
    μ (colors π S T) ≤ b := by
  classical
  let _ := Fintype.ofFinite J
  apply ENNReal.le_of_forall_pos_le_add
  intro ε ep _
  let η := (ε : ℝ≥0∞) / (Fintype.card J : ℝ≥0∞)
  have pos : η ≠ 0 := (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr ep.ne')
    (ENNReal.natCast_ne_top _)).ne'
  choose H sub cp lo using fun k =>
    ((ms k).preimage pc.measurable).exists_isCompact_sdiff_lt (measure_ne_top μ _) pos
  let K (k : J) := π '' H k
  have ins (k : J) : K k ⊆ S k := image_subset_iff.mpr (sub k)
  obtain ⟨U,big,op,r,rp,apart⟩ := stand_apart (K:=K)
    (fun k => (cp k).image pc) (fun k l h => (dis h).mono (ins k) (ins l))
  let bad := fun k => (π ⁻¹' S k) \ H k
  have small : μ (⋃ k, bad k) ≤ ε := by
    apply (measure_iUnion_le bad).trans
    rw [tsum_fintype]
    refine (Finset.sum_le_sum (g:=fun _ => η) (fun k _ => (lo k).le)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact ENNReal.mul_div_le
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (upper U op r rp apart) small))
  intro w wm
  obtain ⟨k,ks,st⟩ := mem_iUnion.mp wm
  by_cases h : w ∈ H k
  · exact Or.inl (mem_iUnion.mpr ⟨k,big k (mem_image_of_mem _ h),st⟩)
  exact Or.inr (mem_iUnion.mpr ⟨k,ks,h⟩)

end
end Aperture101.Motion.Nimbus
