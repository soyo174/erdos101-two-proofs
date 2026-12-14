import EscapePart101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  {Φ : Pt → Pt} {L : Pool Y Φ} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} {F : C(Y,E →L[ℝ] ℝ)} {A : D →L[ℝ] Pt →L[ℝ] E}


open Pack

/-- Subspace of tests converging on a coefficient sequence. -/
def calm (u : ℕ → E) : Submodule ℝ (E →L[ℝ] ℝ) where
  carrier := {g | ∃ y : ℝ, Tendsto (fun n => g (u n)) atTop (𝓝 y)}
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,hx.add hy⟩
  smul_mem' := by
    rintro c a ⟨x,hx⟩
    exact ⟨c*x,hx.const_mul _⟩

/- A single subsequence and one finite vector recover all finite scalar
cluster values even if the vectors themselves have no bounded subsequence. -/
omit [MeasurableSpace E] [BorelSpace E] in
theorem fixed_cluster (u : ℕ → E) :
    ∃ (φ : ℕ → ℕ) (d : E), StrictMono φ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (g : E →L[ℝ] ℝ) (y : ℝ),
        Tendsto (fun n => g (u (φ (ψ n)))) atTop (𝓝 y) → g d = y := by
  classical
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  let S := {n : ℕ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Module.finrank ℝ (calm (u ∘ φ)) = n}
  have big : BddAbove S := by
    refine ⟨Module.finrank ℝ (E →L[ℝ] ℝ),?_⟩
    rintro _ ⟨q,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨φ,hφ,top⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_,id,strictMono_id,rfl⟩) big
  let B := calm (u ∘ φ)
  have stop (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : B = calm (u ∘ (φ ∘ ψ)) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro a ⟨x,hx⟩; exact ⟨x,hx.comp hψ.tendsto_atTop⟩
    · exact top.symm ▸ (le_csSup big ⟨φ ∘ ψ,hφ.comp hψ,rfl⟩)
  have c (g : B) : ∃ y : ℝ, Tendsto (fun n => g.val (u (φ n))) atTop (𝓝 y) := g.property
  choose v hv using c
  let eval : E →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun d g => g.val d
      map_add' := fun x y => funext fun g => map_add g.val x y
      map_smul' := fun r x => funext fun g => map_smul g.val r x }
  have conv : Tendsto (fun n => eval (u (φ n))) atTop (𝓝 v) := tendsto_pi_nhds.mpr hv
  have mem : v ∈ eval.range := eval.range.closed_of_finiteDimensional.mem_of_tendsto conv
    (Eventually.of_forall fun n => ⟨_,rfl⟩)
  obtain ⟨d,hd⟩ := mem
  refine ⟨φ,d,hφ,fun ψ hψ g y hy => ?_⟩
  have hg : g ∈ B := by rw [stop ψ hψ]; exact ⟨y,hy⟩
  exact (congrFun hd ⟨g,hg⟩).trans
    (tendsto_nhds_unique ((hv ⟨g,hg⟩).comp hψ.tendsto_atTop) hy)

end Mom101.Escape.Jet
