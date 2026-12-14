import EscapeSource101
open MeasureTheory Set Filter Topology Rect101 Rect101.Shift
open scoped BoundedContinuousFunction
noncomputable section
namespace Mom101.Escape

variable {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]
  {Q Ω : Set Pt} {B C W H : ℝ}
  {K : ℕ → Pt → Measure X} [∀ j z, IsFiniteMeasure (K j z)]


variable {T : Pt → Measure X} {s : ℕ → ℕ} {R : Frame X} [IsFiniteMeasure (area Q)]

theorem obs_lim (hk : ∀ j, Measurable (K j))
    (bk : ∀ j, ∀ᵐ z ∂area Q, (K j z).real univ ≤ B)
    (weak : ∀ᵐ z ∂area Q, ∀ f : Test X, Tendsto (fun j => obs (K (s j)) f z)
        atTop (𝓝 (obs T f z)))
    (σ : Bump) (v z : Pt) (f : Test X) :
    Tendsto (fun j => ∫ t in Q, grad σ v z t * obs (K (s j)) f t)
      atTop (𝓝 (∫ t in Q, grad σ v z t * obs T f t)) := by
  obtain ⟨h,C,c⟩ := grad_bd σ v z
  refine tendsto_integral_of_dominated_convergence (μ := area Q)
    (fun _ => C*(B*‖f‖)) (fun j => h.aestronglyMeasurable.mul
      (pick_bdd (hk (s j)) (bk (s j)) f).meas) (integrable_const _) ?_ ?_
  · intro j
    filter_upwards [(pick_bdd (hk (s j)) (bk (s j)) f).bd] with t ht
    rw [norm_mul]
    exact mul_le_mul (c _) ht (norm_nonneg _) ((norm_nonneg _).trans (c t))
  · filter_upwards [weak] with t ht
    exact (ht f).const_mul (grad σ v z t)

theorem quiet_of_presented (hk : ∀ j, Measurable (K j))
    (bk : ∀ j, ∀ᵐ z ∂area Q, (K j z).real univ ≤ B)
    (hs : StrictMono s)
    (weak : ∀ᵐ z ∂area Q, ∀ f : Test X, Tendsto (fun j => obs (K (s j)) f z)
        atTop (𝓝 (obs T f z)))
    (op : IsOpen Ω) (sub : Q ⊆ Ω)
    (rep : ∀ f, ∃ C : ℝ, Nonempty (Presented Ω Q R K C f)) : Quiet Q R T := by
  intro n z hz f
  obtain ⟨_,⟨d⟩⟩ := rep f
  have u := (obs_lim hk bk weak (candle n) e₁ z (R.u * f)).add
    (obs_lim hk bk weak (candle n) e₂ z (R.v * f))
  have v := (action_lim hz sub op.measurableSet d.loss d.tips).comp hs.tendsto_atTop
  refine tendsto_nhds_unique u (v.congr fun j => ?_)
  exact congrArg₂ (· + ·) (integral_congr_ae ((d.x (s j)).mono fun _ eq => congrArg (_ * ·) eq))
    (integral_congr_ae ((d.y (s j)).mono fun _ eq => congrArg (_ * ·) eq))

end Mom101.Escape
