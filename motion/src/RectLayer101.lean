import RectThreshold101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

open Sweep
variable {τ : Measure A} [IsProbabilityMeasure τ] {m δ t : ℝ}

/-- The high-x population on every moving quantile contour is sorted
by physical abscissa. This holds even across vertical ties. -/
theorem earlier (dp : 0<δ) (ht : t ∈ Ioo (0:ℝ) 1)
    (low : ∀ᵐ a ∂D.ν, D.x a ≤ m-δ)
    {b c : A} (hb : m+δ ≤ D.x b) (hc : m+δ ≤ D.x c) :
    b ∈ D.below (D.spot (c,t)) ↔ D.cut (b,t) < D.cut (c,t) := by
  let p := D.cut (b,t)
  let q := D.cut (c,t)
  change D.y b < q*D.x b + (D.y c - q*D.x c) ↔ p < q
  constructor
  · intro h
    by_contra! n
    have r := D.order dp ht low hc hb n
    change 0 ≤ (p-q)*m + ((D.y b-p*D.x b)-(D.y c-q*D.x c)) at r
    nlinarith [mul_le_mul_of_nonneg_left (show m ≤ D.x b by linarith) (sub_nonneg.mpr n)]
  · intro h
    have r := D.order dp ht low hb hc h.le
    change 0 ≤ (q-p)*m + ((D.y c-q*D.x c)-(D.y b-p*D.x b)) at r
    nlinarith [mul_lt_mul_of_pos_left (show m < D.x b by linarith) (sub_pos.mpr h)]

theorem tied (dp : 0<δ) (ht : t ∈ Ioo (0:ℝ) 1)
    (low : ∀ᵐ a ∂D.ν, D.x a ≤ m-δ)
    {b c : A} (hb : m+δ ≤ D.x b) (hc : m+δ ≤ D.x c)
    (e : D.cut (b,t) = D.cut (c,t)) :
    D.spot (b,t) = D.spot (c,t) := by
  have r := D.order dp ht low hb hc e.le
  have s := D.order dp ht low hc hb e.ge
  rw [e,sub_self,zero_mul] at r s
  exact Prod.ext e (by linarith)

theorem uniform (dp : 0<δ) (ht : t ∈ Ioo (0:ℝ) 1)
    (low : ∀ᵐ a ∂D.ν, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) (null : ∀ s z, τ {a | D.y a = s*D.x a+z} = 0) :
    τ.map (fun b => D.weight τ (D.spot (b,t))) = volume.restrict (Ioc (0:ℝ) 1) := by
  let f := fun b => D.cut (b,t)
  have mf : Measurable f := D.cut_meas.comp (measurable_id.prodMk measurable_const)
  let ρ := τ.map f
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map mf.aemeasurable
  have : NullSingletonClass ρ := by
    constructor
    intro r
    rw [show ρ = τ.map f from rfl,Measure.map_apply mf (measurableSet_singleton r)]
    by_cases h : ∃ c, m+δ ≤ D.x c ∧ f c = r
    · obtain ⟨c,hc,er⟩ := h
      refine le_bot_iff.mp ((measure_mono_ae ?_).trans
        (null r (D.spot (c,t)).2).le)
      filter_upwards [high] with b hb
      intro eb
      change f b = r at eb
      have s := congrArg Prod.snd (D.tied dp ht low hb hc (eb.trans er.symm))
      change D.y b - f b * D.x b = _ at s
      change D.y b = _
      rw [eb] at s
      linarith
    · have e : ∀ᵐ c ∂τ, f c ≠ r := high.mono (fun c hc t => h ⟨c,hc,t⟩)
      simpa only [ae_iff,not_not] using! e
  refine Eq.trans ?_ (Uniform.push ρ)
  rw [show ρ = τ.map f from rfl,Measure.map_map (Uniform.mono ρ).measurable mf]
  apply Measure.map_congr
  filter_upwards [high] with b hb
  have eq : D.below (D.spot (b,t)) =ᵐ[τ] f ⁻¹' Iio (f b) := by
    filter_upwards [high] with c hc
    exact propext (D.earlier dp ht low hc hb)
  refine (measureReal_congr eq).trans ?_
  change τ.real (f ⁻¹' Iio (f b)) = ρ.real (Iic (f b))
  refine Eq.trans ?_ (measureReal_congr Iio_ae_eq_Iic)
  rw [Measure.real,Measure.real,show ρ = τ.map f from rfl,Measure.map_apply mf measurableSet_Iio]

variable {σ : Measure A} [IsProbabilityMeasure σ] {C : ℝ}

theorem layer (cp : 0<C) (dp : 0<δ) (ht : t ∈ Ioo (0:ℝ) 1)
    (aσ : σ ≪ D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b)
    {r : ℝ} (z : Pt) :
    τ {b | D.rank ((D.rebase aσ).spot (b,t)) ∈ Metric.closedBall z r} ≤
      ENNReal.ofReal (4 * C * D.ratio δ * r) := by
  let W := D.rebase aσ
  let p := fun b => W.spot (b,t)
  let H := {b | D.rank (p b) ∈ Metric.closedBall z r}
  let good := {b | m+δ ≤ D.x b}
  let R := C * D.ratio δ * (2*r)
  have pr := D.rp dp
  let f := fun b => D.weight τ (p b)
  have wid (b c : A) (hb : b ∈ H) (hc : c ∈ H) (gb : b ∈ good) (gc : c ∈ good)
      (l : W.cut (b,t) ≤ W.cut (c,t)) : |f c-f b| ≤ R := by
    refine (D.tight cp dp db high (p b) (p c) l (W.order dp ht low gb gc l)).trans
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg cp.le pr.le))
    rw [two_mul]
    exact (dist_triangle_right _ _ z).trans (add_le_add hc hb)
  by_cases h : (H ∩ good).Nonempty
  · obtain ⟨b,hb,gb⟩ := h
    let I := Icc (f b-R) (f b+R)
    have sub : H ≤ᵐ[τ] f ⁻¹' I := by
      filter_upwards [high] with c gc
      intro hc
      have a : |f c-f b| ≤ R := by
        rcases le_total (W.cut (b,t)) (W.cut (c,t)) with l | l
        · exact wid b c hb hc gb gc l
        rw [abs_sub_comm]; exact wid c b hc hb gc gb l
      exact ⟨by linarith [(abs_le.mp a).1],by linarith [(abs_le.mp a).2]⟩
    have mf : Measurable f :=
      (D.mw τ).comp (W.spot_meas.comp (measurable_id.prodMk measurable_const))
    have ac : τ ≪ D.ν :=
      (Measure.absolutelyContinuous_of_le db).trans Measure.smul_absolutelyContinuous
    have e : τ.map f = volume.restrict (Ioc (0:ℝ) 1) :=
      W.uniform dp ht low high (fun s u => ac (D.zero s u))
    refine (measure_mono_ae sub).trans ?_
    rw [← Measure.map_apply mf (show MeasurableSet I from measurableSet_Icc),e]
    refine (Measure.restrict_le_self I).trans ?_
    unfold I R
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith
  · have e : H ≤ᵐ[τ] (∅ : Set A) := by
      filter_upwards [high] with b gb
      exact fun hb => False.elim (h ⟨b,hb,gb⟩)
    exact (measure_mono_ae e).trans (by simp)

end
end Rect101.Shift.Cut.Sight.Cloud
