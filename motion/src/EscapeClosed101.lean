import EscapePDE101
import Mathlib.Analysis.Calculus.ContDiff.Convolution
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {g : Pt → E}

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {F : C(Y,E →L[ℝ] ℝ)}
  {a : Y → Pt} {R : Pt × Y → ℝ} {d : ℝ} [MeasurableSpace E] [BorelSpace E] {u : Y → ℝ}


/- Finite-dimensional closure on the actual conull set, using pointwise
topology. No choice of interpolation points or measure on coefficients. -/
omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem closed_family (P : Submodule ℝ (Pt → E)) [FiniteDimensional ℝ P]
    (f : ℕ → Pt → E)
    (a : ∀ᵐ z ∂area S, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (b : ∀ᶠ n in atTop, ∃ p ∈ P, EqOn (f n) p S) (ms : MeasurableSet S) :
    ∃ p ∈ P, ∀ᵐ z ∂area S, g z = p z := by
  let D := {z | z ∈ S ∧ Tendsto (fun n => f n z) atTop (𝓝 (g z))}
  let eval : P →ₗ[ℝ] (D → E) :=
    { toFun := fun p z => p.val z.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have t : Tendsto (fun n => fun z : D => f n z.val) atTop
      (𝓝 (fun z : D => g z.val)) :=
    tendsto_pi_nhds.mpr fun i => i.property.2
  have hit : ∀ᶠ n in atTop, (fun z : D => f n z.val) ∈ eval.range := by
    filter_upwards [b] with n hn
    obtain ⟨p,hp,eq⟩ := hn
    exact ⟨⟨p,hp⟩,funext fun z => (eq z.property.1).symm⟩
  obtain ⟨p,hp⟩ := LinearMap.mem_range.mp (eval.range.closed_of_finiteDimensional.mem_of_tendsto t hit)
  refine ⟨p.val,p.property,?_⟩
  filter_upwards [ae_restrict_mem ms,a] with z hz hz'
  exact (congrFun hp ⟨z,hz,hz'⟩).symm

def shell (Q : Set Pt) (n : ℕ) :=
  {z | closedBall z (rad n) ⊆ Q}

theorem shell_mem {n : ℕ} {z : Pt} :
    z ∈ shell Q n ↔ ∀ v : Pt, ‖v‖ ≤ rad n → z+v ∈ Q := by
  constructor
  · intro h v hv
    apply (show closedBall z (rad n) ⊆ Q from h)
    rwa [mem_closedBall,dist_eq_norm_sub,add_sub_cancel_left]
  · intro h t ht
    simpa using h (t-z) (by rwa [mem_closedBall,dist_eq_norm_sub] at ht)

theorem shell_compact (cp : IsCompact Q) (n : ℕ) : IsCompact (shell Q n) := by
  have sub : shell Q n ⊆ Q := fun z hz =>
    (show closedBall z (rad n) ⊆ Q from hz) (mem_closedBall_self (rad_pos n).le)
  apply cp.of_isClosed_subset _ sub
  rw [show shell Q n = ⋂ v, ⋂ (_ : ‖v‖ ≤ rad n), (fun z => z+v) ⁻¹' Q by
    ext z
    simp only [shell_mem,mem_iInter,mem_preimage]]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    cp.isClosed.preimage (continuous_id.add continuous_const)

theorem shell_inside (Q : Set Pt) (n : ℕ) : shell Q n ⊆ interior Q := by
  intro z hz
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds z (rad_pos n)) hz)

theorem shell_convex (cv : Convex ℝ Q) (n : ℕ) : Convex ℝ (shell Q n) := by
  intro x hx y hy a b ha hb h
  refine shell_mem.mpr fun v hv => ?_
  have k := cv (shell_mem.mp hx v hv) (shell_mem.mp hy v hv) ha hb h
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,h,one_smul] at k

theorem shell_event {z : Pt} (hz : z ∈ interior Q) :
    ∀ᶠ n in atTop, z ∈ interior (shell Q n) := by
  filter_upwards [candCore isCompact_singleton (singleton_subset_iff.mpr hz)] with n hn
  exact hn (mem_singleton _)

end Mom101.Escape
