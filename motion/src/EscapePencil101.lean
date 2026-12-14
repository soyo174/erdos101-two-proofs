import EscapeSelect101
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

/-- Simultaneous positive mass from separate exits for a real pencil.
No measurable choice with respect to the pencil parameter is needed. -/
theorem pencil {X Z : Type} [MeasurableSpace X] [AddCommGroup Z] [Module ℝ Z]
    {μ : Measure X} [SFinite μ] {U V : X → ℝ}
    (F : X → Z →ₗ[ℝ] ℝ) (m : ∀ b, Measurable (fun i => F i b))
    (mu : Measurable U) (mv : Measurable V)
    (p : ∀ r : ℝ, ∃ b, 0 < μ {i | U i + r * V i = F i b}) :
    ∃ a b, 0 < μ {i | U i = F i a ∧ V i = F i b} := by
  choose b h using p
  let S (r : ℝ) := {i | U i + r * V i = F i (b r)}
  have ms (r : ℝ) : MeasurableSet (S r) :=
    measurableSet_eq_fun (mu.add (measurable_const.mul mv)) (m _)
  obtain ⟨r,w,ne,hit⟩ : ∃ r w : ℝ, r ≠ w ∧ 0 < μ (S r ∩ S w) := by
    by_contra! e
    have c := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ)
      (fun r => (ms r).nullMeasurableSet)
      (fun r w ne => nonpos_iff_eq_zero.mp (e r w ne))
    rw [show {r | 0 < μ (S r)} = univ from Set.eq_univ_of_forall h] at c
    exact not_countable_univ c
  let d := (r-w)⁻¹ • (b r - b w)
  refine ⟨b r - r • d,d,hit.trans_le (measure_mono ?_)⟩
  intro i hi
  have a : U i + r * V i = F i (b r) := hi.1
  have e : U i + w * V i = F i (b w) := hi.2
  have g : V i = F i d := by
    simp only [d,map_smul,map_sub,smul_eq_mul]
    rw [←div_eq_inv_mul,eq_div_iff (sub_ne_zero.mpr ne)]
    linear_combination a-e
  refine ⟨?_,g⟩
  rw [map_sub,map_smul,smul_eq_mul,←g]
  linear_combination a

abbrev Four (D : Type) := D × D × D × ℝ

def formula (l : C(Y,D →L[ℝ] ℝ)) (x y : Y → ℝ) (i : Y) : Four D →ₗ[ℝ] ℝ where
  toFun p := l i p.1 + x i * l i p.2.1 + y i * l i p.2.2.1 + p.2.2.2 * y i^2
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' t a := by 
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,RingHom.id_apply]
    ring
end Mom101.Escape.Jet
