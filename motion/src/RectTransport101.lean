import RectFit101
import RectJoin101
import EscapePropagate101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}

namespace Pool
open Mom101.Escape

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  {L : Pool A Φ} (E : Equation L W)

/-- Passage from a real incidence pool and unscaled equation to
a.e. affine projections. The fitted residual and all physical offsets
are defined by the actual chart and the fitting functions. -/
theorem transport :
    ∀ᵐ z ∂volume, ∀ C : Chart Φ z, ∀ {o : Pt} {Ω Q : Set Pt} {w h : ℝ},
      0 ≤ w → 0 ≤ h → IsOpen Ω → rect w h ⊆ Ω → Ω ⊆ Metric.closedBall o 1 →
      Convex ℝ Q → IsCompact Q → Q ⊆ interior (rect w h) →
      (∀ᵐ x ∂Mom101.area Q, x ∈ interior Q) → (interior Q)ᶜ.Nonempty →
      (∀ t : ℝ, L.physical.base z {i | L.x i = t} = 0) →
      Spans (L.physical.base z) E.F →
      ∀ {r : ℕ → ℝ}, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      ∀ (T : Fit E C r) {d : ℝ}, Tendsto T.c atTop (𝓝 d) →
      ∀ {l : ENNReal} {D : ℝ}, 0 < l →
      (∀ n, l ≤ Mom101.area Q {x | ‖T.scaled o n x‖ ≤ D}) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : Pt → W, Measurable g ∧
        (∀ᵐ x ∂Mom101.area Q, Tendsto (fun n => T.scaled o (s n) x) atTop (𝓝 (g x))) ∧
        Affine Q (L.physical.base z) (fun a => C.M.symm (axis (L.x a))) E.F g
          (fun p => E.U p.2 * (C.M (p.1-o)).1) d := by
  filter_upwards [L.physical.strips (W := W)] with z hz
  intro C o Ω Q w h hw hh op ins small cv cq sub full nq dif sp r hr sr T d hc l D lp size
  obtain ⟨law,_,mt,_,_,s,hs,_,_,_,hl,_,K,fK,_,sf,st⟩ :=
    hz C hw hh op ins small cv cq sub full nq dif hr sr T.redraw E.U.continuous T.valid E.F
      (T.scaled o) sp T.scales (fun n => ae_of_all _ fun x => T.read o n x)
      hc (T.ms o) size
  have : IsFiniteMeasure (Mom101.area Q) :=
    ⟨by simpa [Mom101.area] using cq.measure_lt_top (μ := volume)⟩
  have mr : Measurable (fun p : Pt × A => E.U p.2 * (C.M (p.1-o)).1) := by fun_prop
  let y : I := ⟨0,by constructor <;> norm_num⟩
  obtain ⟨g,mg,tg,ag⟩ :=
    sf.project mt st sp L.x dif
      (fun a b h => L.physical.transverse C (a,y) (b,y) h)
      cv cq full (lp.trans_le hl) (fun n => T.ms o (s n)) mr (fun _ _ => rfl)
  refine ⟨s,hs,g,mg,tg,?_⟩
  filter_upwards [ag] with a ha
  obtain ⟨S,mS,b⟩ := ha
  refine ⟨S,mS,fun x hx y hy k e => b x hx y hy (k * 2 * ‖C.M.symm (axis (L.x a))‖) ?_⟩
  have p : (L.physical.ux C a,L.physical.vy C a) = (2:ℝ)⁻¹ • ray C.M (L.x a) := by
    change ((ray C.M (L.x a)).1/2,(ray C.M (L.x a)).2/2) = _
    simp only [div_eq_inv_mul]
    rfl
  rw [p, e, ray, smul_smul,smul_smul]
  have nv : ‖C.M.symm (axis (L.x a))‖ ≠ 0 := norm_ne_zero_iff.mpr (ray_ne _ _)
  congr 2
  field_simp

end Pool
end Sight
end
end Rect101.Shift.Cut
