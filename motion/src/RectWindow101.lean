import RectFit101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}


open Motion

theorem fill {S : Set Pt} (hs : MeasurableSet S)
    (bs : volume S ≠ ⊤) :
    ∀ᵐ z ∂volume, z ∈ S → ∀ {o : Pt} {Q : Set Pt}, IsCompact Q →
      Q ⊆ Metric.closedBall o 1 → ∀ {r : ℕ → ℝ}, (∀ n, 0 < r n) →
      Tendsto r atTop (𝓝 0) → ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ᵐ x ∂volume.restrict Q, ∀ᶠ n in atTop, z + r (s n) • (x-o) ∈ S := by
  let f : Fn := S.indicator fun _ => 1
  have fi : Integrable f :=
    (integrable_indicator_iff hs).mpr (integrableOn_const bs)
  filter_upwards [diskCost_ae fi.locallyIntegrable] with z hz
  intro mem o Q cq sub r hr sr
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact cq.measure_lt_top⟩
  have th : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sr,Eventually.of_forall hr⟩
  let g := fun n x => f ((focus z o r hr n).atW x) - f z
  have ig (n) : Integrable (g n) (volume.restrict Q) := by
    have a : Integrable (fun x => f ((focus z o r hr n).atW x)) :=
      ((fi.comp_add_left z).comp_smul (hr n).ne').comp_sub_right o
    exact a.integrableOn.sub (integrable_const _)
  have e : Tendsto (fun n => ∫ x in Q, ‖g n x‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => Physical.scale_bound (focus z o r hr n) fi cq.measurableSet sub) (hz.comp th)
  have u : TendstoInMeasure (volume.restrict Q) g atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (ig n).1) aestronglyMeasurable_zero ?_
    simpa only [sub_zero,eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (ig _),ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal e
  obtain ⟨s,h,t⟩ := u.exists_seq_tendsto_ae
  refine ⟨s,h,?_⟩
  filter_upwards [t] with x hx
  have near : ∀ᶠ n in atTop, -1 < g (s n) x :=
    (tendsto_order.mp hx).1 _ (show (-1:ℝ) < 0 by norm_num)
  filter_upwards [near] with n hn
  by_contra bad
  change -1 < f (z+r (s n) • (x-o)) - f z at hn
  unfold f at hn
  rw [indicator_of_notMem bad,indicator_of_mem mem] at hn
  linarith

namespace Pool
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] {L : Pool A Φ} (E : Equation L W)

/-- The chosen inverse need not be defined correctly on unused rank area.
After an extraction all moving points in the test window are eventually
realized, almost everywhere. -/
theorem window : ∀ᵐ z ∂L.μ.map L.Γ, ∀ C : Chart Φ z,
    ∀ {o : Pt} {Q : Set Pt}, IsCompact Q → Q ⊆ Metric.closedBall o 1 →
    ∀ {r : ℕ → ℝ}, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂volume.restrict Q, Tendsto
      (fun n => (C.h (r (s n)))⁻¹ • (E.ψ (z+r (s n) • (x-o))-C.p))
      atTop (𝓝 (C.M (x-o))) := by
  have eq : ∀ᵐ w ∂L.μ.map L.Γ, Φ (E.ψ w) = w := by
    filter_upwards [witnesses L.μ L.gm (E.coord.and L.realized)] with w hw
    obtain ⟨i,⟨e,a⟩,rfl⟩ := hw
    rw [e,a]
  obtain ⟨S,b,mS,null⟩ := exists_measurable_superset_of_null (ae_iff.mp eq)
  have a : L.μ.map L.Γ ≪ volume :=
    (Measure.absolutelyContinuous_of_le L.bound).trans Measure.smul_absolutelyContinuous
  have typ : ∀ᵐ z ∂L.μ.map L.Γ, z ∉ S := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using null
  have ok (n : ℕ) := fill (mS.compl.inter (measurableSet_closedBall
    (x := (0 : Pt)) (ε := (n:ℝ))))
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  filter_upwards [typ,a.ae_le (ae_all_iff.mpr ok)] with z p hz
  intro C o Q cq sub r hr sr
  obtain ⟨N,hN⟩ := exists_nat_gt (Dist.dist z 0)
  obtain ⟨s,hs,fin⟩ := hz N ⟨p,hN.le⟩ cq sub hr sr
  refine ⟨s,hs,?_⟩
  have th : Tendsto (r ∘ s) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sr.comp hs.tendsto_atTop,Eventually.of_forall fun n => hr (s n)⟩
  filter_upwards [fin] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hx,th.eventually (C.approx ‖x-o‖ (ε/2) (by positivity))] with n good m
  have act : Φ (E.ψ (z + r (s n) • (x-o))) = z + r (s n) • (x-o) :=
    by_contra fun hn => good.1 (b hn)
  specialize m (E.ψ (z + r (s n) • (x-o))) (by
    rw [act,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hr _).le]
    exact (mul_comm _ _).le)
  simp only [Function.comp_apply,act,add_sub_cancel_left,inv_smul_smul₀ (hr _).ne'] at m
  rw [dist_eq_norm]
  exact m.trans_lt (half_lt_self he)

end Pool
end Sight
end
end Rect101.Shift.Cut
