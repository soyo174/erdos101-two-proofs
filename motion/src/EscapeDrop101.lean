import EscapeCut101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

  {x : Y → ℝ} {β : Measure Y} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} 
variable {e : D →L[ℝ] ℝ} {G f : Pt → D}

def lower (l : C(Y,D →L[ℝ] ℝ)) (e : D →L[ℝ] ℝ) : C(Y,e.ker →L[ℝ] ℝ) :=
  ⟨fun y => (l y).comp e.ker.subtypeL,by fun_prop⟩

def lowered (p : Pt →L[ℝ] D) (e : D →L[ℝ] ℝ) (kill : ∀ v, e (p v) = 0) : Pt →L[ℝ] e.ker :=
  p.codRestrict e.ker kill

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
     [MeasurableSpace Y] [BorelSpace Y] in
lemma Chart.lower (p : Chart x l P) (kill : ∀ v, e (P v) = 0) :
    Chart x (Jet.lower l e) (lowered P e kill) := fun a v => p a v

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
lemma Flags.down (h : Flags β x l) (d : D) :
    Flags (β.restrict {y | l y d = 0}) x (lower l e) :=
  h.project d e.ker.subtypeL (lower l e) (fun _ _ => rfl)

omit [MeasurableSpace D] [BorelSpace D] in
lemma drop_size (ne : e ≠ 0) :
    Module.finrank ℝ e.ker < Module.finrank ℝ D := by
  have : FiniteDimensional ℝ D := .of_locallyCompactSpace ℝ
  exact Submodule.finrank_lt (by
    intro h; apply ne; ext v; exact show v ∈ e.ker by rw [h]; exact Submodule.mem_top)

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma reduce_coeff (l : C(Y,D →L[ℝ] ℝ)) (e : D →L[ℝ] ℝ)
    (mf : Measurable f) (mg : Measurable G) :
    ∃ u : Pt → e.ker, Measurable u ∧
      ∀ z, e (f z) ≠ 0 → ∀ y, l y (f z) = 0 → lower l e y (u z) = l y (G z) := by
  classical
  let S := {z | e (f z) ≠ 0}
  have ms : MeasurableSet S := (measurableSet_eq_fun
    (e.continuous.measurable.comp mf) measurable_const).compl
  let v := S.indicator (fun z => G z - (e (G z) / e (f z)) • f z)
  have mv : Measurable v :=
    (mg.sub (((e.continuous.measurable.comp mg).div
      (e.continuous.measurable.comp mf)).smul mf)).indicator ms
  have hv (z : Pt) : v z ∈ e.ker := by
    change e (v z) = 0
    by_cases hz : z ∈ S
    · rw [show v z = _ from Set.indicator_of_mem hz _,map_sub,map_smul,smul_eq_mul,
        div_mul_cancel₀ _ (show e (f z) ≠ 0 from hz),sub_self]
    · rw [show v z = 0 from Set.indicator_of_notMem hz _,map_zero]
  refine ⟨fun z => ⟨v z,hv z⟩,mv.subtype_mk,fun z hz y hy => ?_⟩
  change l y (v z) = _
  rw [show v z = _ from Set.indicator_of_mem (show z ∈ S from hz) _,map_sub,map_smul,hy]
  simp

end Mom101.Escape.Jet
