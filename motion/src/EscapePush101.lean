import EscapePropagate101
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {g : Pt → E}

theorem onerank {L : I → E →L[ℝ] ℝ} (h : ∀ e, ‖e‖ = 1 → ∃ i, L i e ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ e, ‖e‖ * c ≤ ∑ i, ‖L i e‖ := by
  have p : ∃ c : ℝ, 0 < c ∧ ∀ e ∈ sphere (0:E) 1, c ≤ ∑ i, ‖L i e‖ := by
    by_cases ne : (sphere (0:E) 1).Nonempty
    · have co : Continuous (fun e => ∑ i, ‖L i e‖) :=
        continuous_finsetSum _ (fun i _ => (L i).continuous.norm)
      obtain ⟨x,hx,px⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn ne co.continuousOn
      obtain ⟨j,n⟩ := h x (mem_sphere_zero_iff_norm.mp hx)
      exact ⟨∑ i, ‖L i x‖,Finset.sum_pos' (fun i _ => norm_nonneg _)
        ⟨j,Finset.mem_univ _,norm_pos_iff.mpr n⟩,isMinOn_iff.mp px⟩
    exact ⟨1,zero_lt_one,fun e he => False.elim (ne ⟨e,he⟩)⟩
  obtain ⟨c,hc,h⟩ := p
  refine ⟨c,hc,fun e => ?_⟩
  by_cases he : e = 0
  · simp [he]
  have pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have q := h (‖e‖⁻¹ • e) (mem_sphere_zero_iff_norm.mpr
    (by simp only [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']))
  refine (mul_le_mul_of_nonneg_left q pos.le).trans ?_
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [map_smul,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos pos,
      ← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul])

def Push (Q : Set Pt) (v : I → Pt) (g : Pt → E) :=
  ∀ K : ℝ, ∃ H : ℝ, ∀ᵐ z ∂area Q, H < ‖g z‖ →
    ∃ i, ∀ᵐ t : ℝ ∂volume, z + t • v i ∈ Q → K < ‖g (z + t • v i)‖

theorem amplify (mq : MeasurableSet Q) {L : I → E →L[ℝ] ℝ}
    (h : ∀ e, ‖e‖ = 1 → ∃ i, L i e ≠ 0) {A : Set Pt} {N : ℝ}
    (p : ∀ᵐ z ∂area Q, z ∈ A)
    (fixed : ∀ i, ∀ z ∈ A, ∀ x ∈ A, ∀ t : ℝ, x = z + t • v i →
      ‖L i (g z) - L i (g x)‖ ≤ N) : Push Q v g := by
  obtain ⟨c,hc,cm⟩ := onerank h
  intro K
  let B (i : I) := N + ‖L i‖ * K
  have step (i : I) : ∀ᵐ z ∂area Q, ∀ᵐ t : ℝ ∂volume, z + t • v i ∈ Q → z + t • v i ∈ A :=
    ae_restrict_of_ae (ae_step (v i)
      (P := {x | x ∈ Q → x ∈ A}) ((ae_restrict_iff' mq).mp p))
  refine ⟨(∑ i, B i)/c,?_⟩
  filter_upwards [p,ae_all_iff.mpr step] with z hz hv large
  have ex : ∃ i, B i < ‖L i (g z)‖ := by
    by_contra! bad
    exact ((div_lt_iff₀ hc).mp large).not_ge ((cm _).trans (Finset.sum_le_sum fun i _ => bad i))
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,?_⟩
  filter_upwards [hv i] with t ht hm
  by_contra! small
  have k := fixed i z hz _ (ht hm) t rfl
  have l := ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left small (norm_nonneg _))
  exact hi.not_ge ((norm_le_norm_sub_add _ _).trans (add_le_add k l))


variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {F : C(Y,E →L[ℝ] ℝ)}
  {a : Y → Pt} {R : Pt × Y → ℝ} {d : ℝ}

omit [MeasurableSpace Y] in
theorem Affine.push {l : I → Y} (mq : MeasurableSet Q)
    (s : ∀ e : E, ‖e‖ = 1 → ∃ i, F (l i) e ≠ 0)
    (bounded : ∃ N, ∀ t ∈ Q, ∀ y, ‖R (t,y)‖ ≤ N)
    (p : ∀ i, ∃ S : Set Pt, (∀ᵐ z ∂area Q, z ∈ S) ∧
      ∀ z ∈ S, ∀ t ∈ S, ∀ k : ℝ, t = z + k • a (l i) →
       F (l i) (g t) + d * R (t,l i) = F (l i) (g z) + d * R (z,l i)) :
    Push Q (a ∘ l) g := by
  choose S hS f using p
  obtain ⟨N,hN⟩ := bounded
  let U : Set Pt := {z | z ∈ Q ∧ ∀ i, z ∈ S i}
  have m : ∀ᵐ z ∂area Q, z ∈ U := (ae_restrict_mem mq).and (ae_all_iff.mpr hS)
  apply amplify mq (L := fun i => F (l i)) s (N := ‖d‖ * (N+N)) m
  intro i z hz t ht k tk
  have h := f i _ (hz.2 i) _ (ht.2 i) k tk
  rw [show F (l i) (g z) - F (l i) (g t) = d * (R (t,l i) - R (z,l i)) by linarith,
    norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hN _ ht.1 _) (hN _ hz.1 _))) (norm_nonneg _)

end Mom101.Escape
