import RectResolve101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}

open Mom101.Escape

namespace Box
def mid : Pt := (1/2,1/2)
def core := Metric.closedBall mid (1/4)
theorem frame : rect 1 1 ⊆ Metric.ball mid 1 := by
  rintro ⟨x,y⟩ ⟨⟨x₀,x₁⟩,⟨y₀,y₁⟩⟩
  simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,mid,max_lt_iff,abs_lt]
  constructor <;> constructor <;> linarith

theorem within : core ⊆ interior (rect 1 1) := by
  rintro ⟨x,y⟩ h
  simp only [core,Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,mid,max_le_iff,abs_le] at h
  rw [rect,interior_prod_eq,interior_Icc]
  exact ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,
    ⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩

theorem full : ∀ᵐ x ∂Mom101.area core, x ∈ interior core := by
  have h : ∀ᵐ x ∂volume, x ∉ Metric.sphere mid (1/4) := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using volume.addHaar_sphere mid (1/4)
  filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae h] with x hx p
  exact Metric.ball_subset_interior_closedBall ((Metric.mem_closedBall.mp hx).lt_of_ne p)

theorem ne : (interior core).Nonempty :=
  ⟨mid, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩

theorem outside : (interior core)ᶜ.Nonempty := by
  refine ⟨(0,0),fun h => ?_⟩
  have u := interior_subset h
  norm_num [core,Metric.mem_closedBall,mid,Prod.dist_eq,Real.dist_eq] at u

end Box
namespace Pool
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  {L : Pool A Φ} (E : Equation L W) (S : Submodule ℝ C(Pt,W))

def viewed (M : Pt ≃L[ℝ] Pt) (o : Pt) : S →ₗ[ℝ] Pt → W where
  toFun q x := q.val (M (x-o))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def Rule (z : Pt) :=
  ∀ {U : Set Pt}, Convex ℝ U → IsOpen U → ∀ f : Pt → W, ContDiff ℝ (2:ℕ) f →
    PDE U (L.physical.base z) (fun a => axis (L.x a)) E.F E.U 0 f →
      ∃ q ∈ S, EqOn f q U

omit [ProperSpace W] [BorelSpace W] in
theorem translate (M : Pt ≃L[ℝ] Pt) (o : Pt) (Q : Set Pt) (h : Rule E S z) :
    KernelRule Q (L.physical.base z) (fun a => M.symm (axis (L.x a))) E.F E.U
      (LinearMap.range (viewed S M o)) := by
  intro U cv op _ f df pde
  let b : Pt → Pt := fun x => M.symm x + o
  have c : Convex ℝ (b ⁻¹' U) := by
    intro x hx y hy a d ha hd ss
    have e : b (a • x + d • y) = a • b x + d • b y := by
      simp only [b,map_add,map_smul,smul_add]
      rw [add_add_add_comm,← add_smul,ss,one_smul]
    rw [mem_preimage,e]
    exact cv hx hy ha hd ss
  have db : ContDiff ℝ (2:ℕ) b := M.symm.contDiff.add contDiff_const
  have s : PDE (b ⁻¹' U) (L.physical.base z) (fun a => axis (L.x a)) E.F E.U 0 (f ∘ b) := by
    filter_upwards [pde] with a ha
    intro y hy
    have der : HasFDerivAt b M.symm.toContinuousLinearMap y := M.symm.hasFDerivAt.add_const o
    rw [(((df.differentiable (by norm_num) (b y)).hasFDerivAt).comp y der).fderiv]
    exact ha (b y) hy
  obtain ⟨q,mq,cq⟩ := h c (op.preimage db.continuous) (f ∘ b) (df.comp db) s
  refine ⟨_,⟨⟨q,mq⟩,rfl⟩,?_⟩
  intro x hx
  have e : b (M (x-o)) = x := by simp [b]
  change f x = q (M (x-o))
  have hq := cq (x := M (x-o)) (by rwa [mem_preimage,e])
  rwa [Function.comp_apply,e] at hq

/-- Local transport with no quantile, geometry window, redraw, or
coordinate-change hypotheses remaining in the statement. -/
theorem local_transport :
    ∀ᵐ z ∂L.μ.map L.Γ, Nonempty (Chart Φ z) →
      (∀ t : ℝ, L.physical.base z {i | L.x i = t} = 0) →
      Spans (L.physical.base z) E.F →
      ∀ (S : Submodule ℝ C(Pt,W)) [FiniteDimensional ℝ S],
      Stable (S : Set C(Pt,W)) →
      (∀ P ∈ S, ∀ a t,
        E.F a (P (move (L.x a) (L.y a) t)) = E.F a (P (move (L.x a) (L.y a) 0))) →
      Rule E S z →
      (∃ B : Pt →L[ℝ] W, ∀ᵐ a ∂L.physical.base z, E.F a (B (axis (L.x a))) = E.U a) ∧
        (E.U = 0 → ∃ P ∈ S, Touch E P) := by
  filter_upwards [resolution E] with z h
  rintro ⟨C⟩ dif sp S fin stable along ker
  apply h C zero_le_one zero_le_one Metric.isOpen_ball Box.frame Metric.ball_subset_closedBall
    (convex_closedBall _ _) (isCompact_closedBall _ _) Box.within Box.full Box.outside Box.ne
    dif sp S stable along _ (translate E S C.M Box.mid Box.core ker)
  rintro p ⟨q,rfl⟩
  exact ⟨q,q.property,fun _ => rfl⟩

end Pool
end Sight
end
end Rect101.Shift.Cut
