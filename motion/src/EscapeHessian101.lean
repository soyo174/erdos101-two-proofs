import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import EscapeScale101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

/-- A model consists of a subspace of possible first derivatives, and
a fixed (possibly zero) Hessian. The last condition is entirely algebraic:
every symmetric bilinear map taking values there is a multiple of H. -/
structure Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : Submodule ℝ (Pt →L[ℝ] E)
  H : Pt →L[ℝ] Pt →L[ℝ] E
  symm : ∀ x y, H x y = H y x
  maps : ∀ x, H x ∈ L
  rank : H = 0 ∨ Function.Injective H
  rigid : ∀ B : Pt →L[ℝ] Pt →L[ℝ] E, (∀ x y, B x y = B y x) →
    (∀ x, B x ∈ L) → ∃ t : ℝ, B = t • H

variable [FiniteDimensional ℝ E]

theorem deriv_mem {J : Submodule ℝ E} {D : Pt →L[ℝ] E} {x : Pt}
    (op : IsOpen U) (hx : x ∈ U) (hg : HasFDerivAt g D x)
    (ms : ∀ z ∈ U, g z ∈ J) (v : Pt) : D v ∈ J := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have a := ((show HasFDerivAt g D (x+(0:ℝ) • v) by simpa using hg).comp_hasDerivAt 0 h)
  refine J.closed_of_finiteDimensional.mem_of_tendsto a.tendsto_slope ?_
  have nb := h.continuousAt.eventually (op.eventually_mem (by simpa using hx))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds nb] with t ht
  rw [slope_def_module]
  exact J.smul_mem _ (J.sub_mem (ms _ ht) (ms _ (by simpa using hx)))

namespace Model
variable (P : Model E)

theorem hessian (cv : Convex ℝ U) (op : IsOpen U) (hg : ContDiff ℝ (2:ℕ) g)
    (ms : ∀ z ∈ U, fderiv ℝ g z ∈ P.L) :
    ∃ t : ℝ, ∀ z ∈ U, HasFDerivAt (fderiv ℝ g) (t • P.H) z := by
  have hh : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have step (z : Pt) (hz : z ∈ U) : ∃ t : ℝ, HasFDerivAt (fderiv ℝ g) (t • P.H) z := by
    have symm : IsSymmSndFDerivAt ℝ g z := hg.contDiffAt.isSymmSndFDerivAt (by simp)
    obtain ⟨t,ht⟩ := P.rigid _ symm (deriv_mem op hz (hh z).hasFDerivAt ms)
    exact ⟨t, ht ▸ (hh z).hasFDerivAt⟩
  rcases P.rank with zero | inj
  · refine ⟨0,fun z hz => ?_⟩
    obtain ⟨t,ht⟩ := step z hz
    have h : (0:ℝ) • P.H = t • P.H := by
      rw [zero]
      exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y =>
        show (0:ℝ) • (0:E) = t • (0:E) by simp
    rw [h]
    exact ht
  · exact common inj cv op step

omit [FiniteDimensional ℝ E] in
theorem piece_deriv (t : ℝ) (B : Pt →L[ℝ] E) (x : Pt) :
    HasFDerivAt (fun z => (t/2) • P.H z z + B z) (t • P.H x + B) x := by
  have e : P.H.flip x = P.H x := ContinuousLinearMap.ext (fun y => P.symm y x)
  have q := ((P.H.hasFDerivAt.clm_apply ((ContinuousLinearMap.id ℝ Pt).hasFDerivAt (x := x))).const_smul (t/2)).add
    B.hasFDerivAt
  simp only [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_apply,e] at q
  have k : t • P.H x = (t/2) • (P.H x + P.H x) := by
    apply ContinuousLinearMap.ext
    intro y
    change t • P.H x y = (t/2) • (P.H x y + P.H x y)
    module
  rw [k]
  exact q

theorem model (cv : Convex ℝ U) (op : IsOpen U) (hg : ContDiff ℝ (2:ℕ) g)
    (ms : ∀ z ∈ U, fderiv ℝ g z ∈ P.L) :
    ∃ (t : ℝ) (B : Pt →L[ℝ] E) (_ : B ∈ P.L) (b : E),
      ∀ z ∈ U, g z = (t/2) • P.H z z + B z + b := by
  rcases U.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · exact ⟨0,0,P.L.zero_mem,0,fun _ h' => False.elim (by simp [h] at h')⟩
  obtain ⟨t,ht⟩ := P.hessian cv op hg ms
  obtain ⟨B,hB⟩ := op.exists_eq_add_of_fderiv_eq cv.isPreconnected
    (f := fderiv ℝ g) (g := (t • P.H : Pt →L[ℝ] Pt →L[ℝ] E))
    (fun x hx => (ht x hx).differentiableAt.differentiableWithinAt)
    (t • P.H).differentiable.differentiableOn (𝕜 := ℝ) (fun x hx => by 
      rw [(ht x hx).fderiv,(t • P.H).hasFDerivAt.fderiv])
  have mB : B ∈ P.L := by
    have mh := P.L.sub_mem (ms z hz) (P.L.smul_mem t (P.maps z))
    rw [hB hz] at mh
    change t • P.H z + B - t • P.H z ∈ P.L at mh
    rw [add_sub_cancel_left] at mh
    exact mh
  refine ⟨t,B,mB,?_⟩
  exact op.exists_eq_add_of_fderiv_eq cv.isPreconnected
    (hg.differentiable (by norm_num)).differentiableOn
    (g := fun x => (t/2) • P.H x x + B x)
    (fun x _ => (P.piece_deriv t B x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [hB hx,(P.piece_deriv t B x).fderiv]; rfl)
end Model
end Mom101.Escape.Jet
