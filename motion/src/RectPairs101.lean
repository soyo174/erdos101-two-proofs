import RectRank101
import RectExit101
namespace Rect101.Shift.Cut.Sight
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Cloud
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] [CompactSpace A] [Nonempty A]
    (D : Cloud A) (η : Measure (A × A))

/-- Transport of arbitrary statements, including nonmeasurable predicates.
Arguments are label, physical mark and rank mark, in that order. -/
structure Joined (L : Pool A D.rank) : Prop where
  label : L.x = D.x
  ord : L.y = D.y
  nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0
  mass : L.μ univ = η univ
  image : L.μ.map L.Γ = η.map (D.rank ∘ D.point)
  raw : volume ⊗ₘ L.labels = η.map (fun i => (D.rank (D.point i),i.1))
  ae : ∀ P : A → Pt → Pt → Prop,
    (∀ᵐ i ∂L.μ, P i.1 (move (D.x i.1) (D.y i.1) (L.s i.1 i.2)) (L.Γ i)) ↔
    ∀ᵐ i ∂η, P i.1 (D.point i) (D.rank (D.point i))

theorem asPool (K : ℝ) (hk : D.K ≤ K)
    (pairs : η ≤ ENNReal.ofReal K • D.ν.prod D.ν)
    (area : η.map (D.rank ∘ D.point) ≤ ENNReal.ofReal K • volume) :
    ∃ L : Pool A D.rank, D.Joined η L := by
  have : IsFiniteMeasure η :=
    ⟨(pairs univ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have ac : η ≪ D.ν.prod D.ν :=
    (Measure.absolutelyContinuous_of_le pairs).trans Measure.smul_absolutelyContinuous
  obtain ⟨L,_,m,_,g,x,y,s,b,im⟩ := D.produce η K hk pairs area
  refine ⟨L,x,y,b,?_,im,?_,?_⟩
  · rw [m,Measure.map_apply D.mpa MeasurableSet.univ,preimage_univ]
  · rw [L.labels_push,m,g,Measure.map_map (D.sweep.meas.prodMk measurable_fst) D.mpa]
    exact Measure.map_congr (Eventually.of_forall fun i =>
      Prod.ext (D.rank_params i).symm rfl)
  · intro P
    rw [m,s,g]
    have e : ∀ᵐ i ∂η, P (D.params i).1
        (move (D.x (D.params i).1) (D.y (D.params i).1)
          (D.select (D.params i).1 (D.params i).2))
        (D.sweep.path (D.params i)) ↔ P i.1 (D.point i) (D.rank (D.point i)) := by
      filter_upwards [ac.ae_le D.recover] with i hi
      rw [D.rank_params]
      change P i.1 (move (D.x i.1) (D.y i.1) (D.select i.1 (D.quant i))) _ ↔ _
      rw [hi]
      rfl
    constructor
    · intro h
      filter_upwards [ae_of_ae_map D.mpa.aemeasurable h,e] with i hi he
      exact he.mp hi
    · intro h
      filter_upwards [witnesses η D.mpa (e.and h)] with i hi
      obtain ⟨j,⟨he,hj⟩,rfl⟩ := hi
      exact he.mpr hj

namespace Joined
variable {D : Cloud A} {η : Measure (A × A)} {L : Pool A D.rank} (J : D.Joined η L)
include J

theorem positive (P : A → Pt → Pt → Prop) :
    0 < L.μ {i | P i.1 (move (D.x i.1) (D.y i.1) (L.s i.1 i.2)) (L.Γ i)} ↔
    0 < η {i | P i.1 (D.point i) (D.rank (D.point i))} := by
  simpa only [ae_iff,not_not,ne_eq,← pos_iff_ne_zero] using
    (J.ae (fun a p z => ¬ P a p z)).not

theorem my : Measurable L.y := J.ord.symm ▸ D.my

theorem retained (h : η ≠ 0) : L.μ ≠ 0 := by
  intro e
  have u := J.mass
  rw [e,Measure.coe_zero,Pi.zero_apply] at u
  exact h (Measure.measure_univ_eq_zero.mp u.symm)

theorem lift {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : C(A,W →L[ℝ] ℝ)) (U V : C(A,ℝ)) (G : Pt → W)
    (eq : ∀ᵐ i ∂η, F i.1 (G (D.rank (D.point i))) = V i.1 - D.cross i * U i.1) :
    ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1 :=
  (J.ae (fun a p z => F a (G z) = V a - p.1 * U a)).mpr eq

end Joined
end Cloud
end
end Rect101.Shift.Cut.Sight
