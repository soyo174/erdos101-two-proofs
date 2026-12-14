import RectBills101

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section

variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MetricSpace J] [MeasurableSpace J] [BorelSpace J] [CompactSpace J] [SecondCountableTopology J]

namespace Motion

theorem assemble (P : Fiber A J) :
    ∀ᵐ z ∂volume, ∀ {B : ℝ} (F : Motion P B),
      Continuous F.D → Continuous F.V → (∀ᵐ j ∂P.β z, F.D j = F.V j) →
      ∀ {o : Pt} {Ω : Set Pt}, MeasurableSet Ω → Ω ⊆ Metric.closedBall o 1 →
      ∀ {r δ : ℕ → ℝ} (hr : ∀ n, 0 < r n), Tendsto r atTop (𝓝 0) →
        (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ T : ℕ → Score A J B,
        (∀ n, Near P (focus z o r hr n) (T n) (δ n)) →
      ∃ L : ℕ → Leaf Ω (B*B*P.K),
        Tendsto (fun n => (L n).loss) atTop (𝓝 0) ∧
        Tendsto (fun n => (L n).tips) atTop (𝓝 0) ∧
        (∀ n x, (L n).X x = ∫ j, (T n).a (x,j) * (F.D j).1 ∂P.β (z + r n • (x - o))) ∧
        (∀ n x, (L n).Y x = ∫ j, (T n).a (x,j) * (F.D j).2 ∂P.β (z + r n • (x - o))) := by
  have domain : ∀ᵐ i ∂law P.ν, i.2 ∈ Icc (0:ℝ) 1 := by
    exact ae_restrict_of_forall_mem (measurableSet_Ioc.preimage measurable_snd)
      (fun _ h => ⟨h.1.le,h.2⟩)
  have hi (f : C(J,ℝ)) : LocallyIntegrable (observe P.β f) :=
    (P.integrate (f.continuous.measurable.comp measurable_snd)
      (fun p => f.norm_coe_le_norm p.2)).locallyIntegrable
  obtain ⟨S,hS⟩ := collect P.meas P.hk P.total (Eventually.of_forall P.limit)
    domain (ends P) P.β P.hk P.mass hi
  filter_upwards [hS] with z hz
  intro B F cd cv eq o Ω hs sub r δ hr sr hd sd T hn
  obtain ⟨k,_,ready,di⟩ := hz r hr sr
  obtain ⟨ε,se,ce⟩ := di ⟨F.D,cd⟩ ⟨F.V,cv⟩ eq
  let p := F.plan S hr T hs sub hd sd hn se ce
  exact ⟨fun j => p.family (k j) j,(ready p).loss,(ready p).tips,fun _ _ => rfl,fun _ _ => rfl⟩

end Motion
end
end Rect101.Shift.Cut

/- Reconstructed observable trace API: normalize the conditional speed
before projecting to the compact angle interval. -/
namespace Rect101.Shift.Cut.Graph
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
structure Trace (J X : Type) [MeasurableSpace J] [MeasurableSpace X] where
  angle : Pt × J → X
  speed : J → ℝ
  ma : Measurable angle
  ms : Measurable speed
  nn : ∀ j, 0 ≤ speed j
  top : ∃ B : ℝ, ∀j,speed j ≤ B

namespace Trace
variable {A J X : Type} [MeasurableSpace A] [MeasurableSpace J] [MeasurableSpace X]
    (G : Trace J X) (P : Fiber A J) (Z : Zoom) (x : Pt)
def lawAt : Measure X :=
  ((P.β (Z.atW x)).withDensity (fun j => ENNReal.ofReal (G.speed j))).map
    (fun j => G.angle (x,j))
instance : IsFiniteMeasure (G.lawAt P Z x) := by
  obtain ⟨B,b⟩ := G.top
  have h : Integrable G.speed (P.β (Z.atW x)) :=
    Integrable.of_bound G.ms.aestronglyMeasurable B (Eventually.of_forall fun j =>
      (Real.norm_of_nonneg (G.nn j)).le.trans (b j))
  have := isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
  unfold lawAt
  infer_instance
theorem read {f : X → ℝ} (mf : Measurable f) :
    (∫ a,f a ∂G.lawAt P Z x) =
      ∫ j, G.speed j * f (G.angle (x,j)) ∂P.β (Z.atW x) := by
  rw [lawAt, integral_map (show Measurable (fun j => G.angle (x,j)) from G.ma.comp measurable_prodMk_left).aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ G.ms.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun j => by
    simp only [ENNReal.toReal_ofReal (G.nn j),smul_eq_mul])
theorem project {f u : X → ℝ} {D : J → ℝ} (mf : Measurable f) (mu : Measurable u)
    (e : ∀ j,D j = G.speed j * u (G.angle (x,j))) :
    (∫ j,f (G.angle (x,j)) * D j ∂P.β (Z.atW x)) =
    (∫ a,u a * f a ∂G.lawAt P Z x) := by
  rw [G.read P Z x (f:=fun a => u a*f a) (mu.mul mf)]
  exact integral_congr_ae (Eventually.of_forall fun j => by dsimp only; rw [e];ring)
end Trace
end
end Rect101.Shift.Cut.Graph
