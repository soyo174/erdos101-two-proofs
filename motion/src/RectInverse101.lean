import RectPool101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}
theorem close_inverse (C : Chart Φ z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ q : Pt, Dist.dist (Φ q) z < δ → Dist.dist q C.p < ε := by
  let M := C.M.toContinuousLinearMap
  have t : Tendsto (fun r => C.h r * (1 + ‖M‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using C.small.mul_const (1 + ‖M‖)
  obtain ⟨r,h,b,e,p⟩ := (C.pos.and ((C.approx 1 1 one_pos).and
    ((t.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin))).exists
  have hr : 0 < r := p
  refine ⟨r,hr,fun q hq => ?_⟩
  rw [dist_eq_norm] at hq ⊢
  specialize b q (by simpa using hq.le)
  have a : ‖r⁻¹ • (Φ q - z)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr,mul_one]
    exact hq.le
  have u := (M.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) a)
  have l := (norm_le_norm_sub_add ((C.h r)⁻¹ • (q - C.p)) (M (r⁻¹ • (Φ q - z)))).trans
    (add_le_add b u)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h] at l
  exact l.trans_lt e

namespace Pool
variable (L : Pool A Φ)
omit [CompactSpace A] [Nonempty A] [SecondCountableTopology A] [BorelSpace A] in
theorem realized [Nonempty A] : ∀ᵐ i ∂L.μ,
    Φ (move (L.x i.1) (L.y i.1) (L.s i.1 i.2)) = L.Γ i := by
  have a : L.μ ≪ law L.ν :=
    (Measure.absolutelyContinuous_of_le L.dom).trans Measure.smul_absolutelyContinuous
  filter_upwards [L.line,a.ae_le L.inside] with i h t
  exact h.2 i.2 t

/-- No Borel inverse assumption is needed: uniqueness and continuity on
a full marginal set come from the relative charts. -/
theorem inverse (h : ∀ᵐ i ∂L.μ, Nonempty (Chart Φ (L.Γ i))) :
    ∃ ψ : Pt → Pt, Measurable ψ ∧
      ∀ᵐ i ∂L.μ, ψ (L.Γ i) = move (L.x i.1) (L.y i.1) (L.s i.1 i.2) := by
  classical
  have e : ∀ᵐ z ∂L.μ.map L.Γ, Nonempty (Chart Φ z) ∧ ∃ q, Φ q = z := by
    filter_upwards [witnesses L.μ L.gm (h.and L.realized)] with z hz
    obtain ⟨i,⟨m,p⟩,rfl⟩ := hz
    exact ⟨m,_,p⟩
  obtain ⟨s,sub,ms,null⟩ := exists_measurable_superset_of_null (ae_iff.mp e)
  have d (x : Pt) (hx : x ∈ sᶜ) : Nonempty (Chart Φ x) ∧ ∃ q, Φ q = x :=
    by_contra fun hn => hx (sub hn)
  let f : Pt → Pt := fun x => if hx : x ∈ sᶜ then (d x hx).2.choose else 0
  have a (x : Pt) (hx : x ∈ sᶜ) : Φ (f x) = x := by
    simp only [f,dif_pos hx]
    exact (d x hx).2.choose_spec
  have cf : ContinuousOn f sᶜ := by
    intro x hx
    obtain ⟨C⟩ := (d x hx).1
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,b⟩ := close_inverse C he
    refine ⟨δ,hδ,fun y hy p => ?_⟩
    rw [anchor C (a x hx)]
    exact b (f y) (by rwa [a y hy])
  have gg : ∀ᵐ z ∂L.μ.map L.Γ, z ∈ sᶜ := by
    simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using null
  refine ⟨_,cf.measurable_piecewise (continuous_const (y := (0:Pt))).continuousOn ms.compl,?_⟩
  filter_upwards [ae_of_ae_map L.gm.aemeasurable gg,h,L.realized] with i hi hh t
  obtain ⟨C⟩ := hh
  rw [piecewise_eq_of_mem _ _ _ hi]
  exact (anchor C (a _ hi)).trans (anchor C t).symm

end Pool
end Sight
end
end Rect101.Shift.Cut
