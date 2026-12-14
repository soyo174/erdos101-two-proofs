import RectReindex101
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped MeasureTheory
noncomputable section

structure Zoom where
  z : Pt
  o : Pt
  r : ℝ
  pos : 0 < r

namespace Zoom
variable (Z : Zoom)
def atX (w : Pt) := Z.o + Z.r⁻¹ • (w - Z.z)
def atW (x : Pt) := Z.z + Z.r • (x - Z.o)
theorem xw (x : Pt) : Z.atX (Z.atW x) = x := by
  rw [atX,atW,add_sub_cancel_left,inv_smul_smul₀ Z.pos.ne',add_sub_cancel]
theorem wx (w : Pt) : Z.atW (Z.atX w) = w := by
  rw [atX,atW,add_sub_cancel_left,smul_inv_smul₀ Z.pos.ne',add_sub_cancel]
theorem mx : Measurable Z.atX := by unfold atX; fun_prop
theorem mw : Measurable Z.atW := by unfold atW; fun_prop
theorem qmw : Measure.QuasiMeasurePreserving Z.atW volume volume := by
  have t := (measurePreserving_add_right (volume : Measure Pt) (-Z.o)).quasiMeasurePreserving
  simp only [← sub_eq_add_neg] at t
  exact (measurePreserving_add_left volume Z.z).quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_smul volume Z.pos.ne').comp t)

theorem preball {Ω : Set Pt} (sub : Ω ⊆ Metric.closedBall Z.o 1) :
    Z.atX ⁻¹' Ω ⊆ Metric.closedBall Z.z Z.r := by
  intro w h
  have e := sub h
  rw [Metric.mem_closedBall,dist_eq_norm,atX,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Z.pos),inv_mul_le_iff₀ Z.pos,mul_one] at e
  rwa [Metric.mem_closedBall,dist_eq_norm]

theorem scaled (f : Pt → ℝ) :
    (∫ x, f (Z.atW x)) = (Z.r^2)⁻¹ * ∫ w, f w := by
  have t := Measure.integral_comp_smul_of_nonneg (volume : Measure Pt)
    (fun x => f (Z.z+x)) Z.r (hR := Z.pos.le)
  rw [Module.finrank_prod,Module.finrank_self,integral_add_left_eq_self,smul_eq_mul] at t
  exact (integral_sub_right_eq_self (fun x => f (Z.z + Z.r • x)) Z.o).trans t

theorem deriv {γ : ℝ → Pt} {t : ℝ} {v : Pt} (hd : HasDerivAt γ v t) :
    HasDerivAt (fun a => Z.atX (γ a)) (Z.r⁻¹ • v) t :=
  (((hd.sub_const Z.z).const_smul Z.r⁻¹).const_add Z.o)

theorem lip {γ : ℝ → Pt} {I : Set ℝ} {L : NNReal} (h : LipschitzOnWith L γ I) :
    ∃ K, LipschitzOnWith K (fun t => Z.atX (γ t)) I := by
  refine ⟨‖Z.r⁻¹‖₊ * L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  simp only [atX,dist_add_left,dist_smul₀,dist_sub_right,NNReal.coe_mul,
    coe_nnnorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.dist_le_mul x hx y hy) (norm_nonneg _)

end Zoom

/-- Raw conditioning: an equality of measures, not a vector test identity. -/
structure Fiber (A J : Type) [MeasurableSpace A] [MeasurableSpace J] where
  ν : Measure A
  fin : IsFiniteMeasure ν
  Γ : A × ℝ → Pt
  mark : A × ℝ → J
  θ : A × ℝ → ℝ
  β : Kernel Pt J
  fixed : IsFiniteKernel β
  K : ℝ
  hk : 0 ≤ K
  mass : ∀ᵐ w ∂volume, (β w).real univ ≤ K
  meas : Measurable Γ
  tag : Measurable mark
  wt : Measurable θ
  limit : ∀ i, θ i ∈ Icc 0 K
  push : ((law ν).withDensity (fun i => ENNReal.ofReal (θ i))).map
    (fun i => (Γ i,mark i)) = volume ⊗ₘ β

attribute [instance] Fiber.fin Fiber.fixed

variable {A J : Type} [MeasurableSpace A] [MeasurableSpace J]

namespace Fiber
variable (P : Fiber A J)
theorem total : Integrable P.θ (law P.ν) :=
  Integrable.of_bound P.wt.aestronglyMeasurable P.K (Eventually.of_forall fun i =>
    (Real.norm_of_nonneg (P.limit i).1).le.trans (P.limit i).2)

theorem finite : IsFiniteMeasure (volume ⊗ₘ P.β) := by
  rw [← P.push]
  have := isFiniteMeasure_withDensity_ofReal P.total.hasFiniteIntegral
  infer_instance

theorem change {g : Pt × J → ℝ} {L : ℝ}
    (mg : Measurable g) (bg : ∀ p, ‖g p‖ ≤ L) :
    (∫ w, ∫ j, g (w,j) ∂P.β w) =
      ∫ i, P.θ i * g (P.Γ i,P.mark i) ∂law P.ν := by
  have := P.finite
  have h : Integrable g (volume ⊗ₘ P.β) :=
    Integrable.of_bound mg.aestronglyMeasurable L (Eventually.of_forall bg)
  rw [← Measure.integral_compProd h, ← P.push, integral_map
    (P.meas.prodMk P.tag).aemeasurable mg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      P.wt.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun i => by
    dsimp
    rw [ENNReal.toReal_ofReal (P.limit i).1])

theorem integrate {g : Pt × J → ℝ} {L : ℝ}
    (mg : Measurable g) (bg : ∀ p, ‖g p‖ ≤ L) :
    Integrable (fun w => ∫ j, g (w,j) ∂P.β w) := by
  have := P.finite
  have h : Integrable g (volume ⊗ₘ P.β) :=
    Integrable.of_bound mg.aestronglyMeasurable L (Eventually.of_forall bg)
  exact ((Measure.integrable_compProd_iff h.aestronglyMeasurable).mp h).2.mono'
    (mg.stronglyMeasurable.integral_kernel_prod_right' (κ := P.β)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)

variable (Z : Zoom)
def value (g : Pt × J → ℝ) (x : Pt) := ∫ j, g (x,j) ∂P.β (Z.atW x)
def coeff (g : Pt × J → ℝ) (i : A × ℝ) :=
  P.θ i * g (Z.atX (P.Γ i),P.mark i) / Z.r^2

theorem value_int {g : Pt × J → ℝ} {L : ℝ}
    (mg : Measurable g) (bg : ∀ p, ‖g p‖ ≤ L) :
    Integrable (P.value Z g) := by
  let h := fun p : Pt × J => g (Z.atX p.1,p.2)
  have mh : Measurable h := mg.comp ((Z.mx.comp measurable_fst).prodMk measurable_snd)
  have t := (((P.integrate mh (fun p => bg _)).comp_add_left Z.z).comp_smul Z.pos.ne').comp_sub_right Z.o
  change Integrable (fun x => ∫ j, h (Z.atW x,j) ∂P.β (Z.atW x)) at t
  simp only [h,Z.xw] at t
  exact t

theorem value_bound {g : Pt × J → ℝ} {L : ℝ}
    (hl : 0 ≤ L) (bg : ∀ p, ‖g p‖ ≤ L) :
    ∀ᵐ x ∂volume, |P.value Z g x| ≤ L * P.K := by
  filter_upwards [Z.qmw.ae P.mass] with x hx
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (μ := P.β (Z.atW x)) (Eventually.of_forall fun j => bg (x,j))).trans
    (mul_le_mul_of_nonneg_left hx hl)

theorem coeff_int {g : Pt × J → ℝ} {L : ℝ}
    (mg : Measurable g) (bg : ∀ p, ‖g p‖ ≤ L) :
    Integrable (P.coeff Z g) (law P.ν) :=
  (P.total.mul_bdd (mg.comp ((Z.mx.comp P.meas).prodMk P.tag)).aestronglyMeasurable
    (Eventually.of_forall fun _ => bg _)).div_const _

theorem represent {N : ℕ} (hN : 0 < N) {g : Pt × J → ℝ} {L : ℝ}
    (mg : Measurable g) (bg : ∀ p, ‖g p‖ ≤ L) {Ω : Set Pt} {u : Fn} (hu : LocalTest Ω u) :
    (∫ x, u x * P.value Z g x) =
      ∫ i, u (Z.atX (P.Γ (drop i))) * split N (P.coeff Z g) i ∂clock N P.ν := by
  obtain ⟨M,b⟩ := hu.cp.exists_bound_of_continuous hu.reg.continuous
  have mu := hu.reg.continuous.measurable
  rw [split_test (g := fun i => u (Z.atX (P.Γ i))) hN ((P.coeff_int Z mg bg).bdd_mul
    (mu.comp (Z.mx.comp P.meas)).aestronglyMeasurable (Eventually.of_forall fun _ => b _))]
  let t := fun p : Pt × J => u (Z.atX p.1) * g (Z.atX p.1,p.2)
  have mt : Measurable t := (mu.comp (Z.mx.comp measurable_fst)).mul
    (mg.comp ((Z.mx.comp measurable_fst).prodMk measurable_snd))
  have bt : ∀ p, ‖t p‖ ≤ M*L := fun p => by
    unfold t
    rw [norm_mul]
    exact mul_le_mul (b _) (bg _) (norm_nonneg _) ((norm_nonneg _).trans (b 0))
  have h := Z.scaled (fun w => ∫ j, t (w,j) ∂P.β w)
  rw [P.change mt bt] at h
  simp only [t,Z.xw,integral_const_mul] at h
  refine h.trans ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by unfold coeff; ring)

end Fiber
end
end Rect101.Shift.Cut
