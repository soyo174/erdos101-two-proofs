import EscapeTrap101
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
def face (l : C(Y,D →L[ℝ] ℝ)) (B : List D) : Set Y :=
  {y | ∀ d ∈ B, l y d = 0}

/-- All positive finite intersections of linear incidences still carry a row law. -/
def Flags (β : Measure Y) (x : Y → ℝ) (l : C(Y,D →L[ℝ] ℝ)) :=
  ∀ B : List D, β (face l B) ≠ 0 → Rows (β.restrict (face l B)) x l

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
lemma face_ms (l : C(Y,D →L[ℝ] ℝ)) (B : List D) : MeasurableSet (face l B) := by
  induction B with
  | nil => simp [face]
  | cons d B ih =>
    rw [show face l (d::B) = slab l d 0 ∩ face l B by ext; simp [face,slab_zero]]
    exact (slab_ms _ _).inter ih

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
theorem Flags.of_rows [IsFiniteMeasure β] (ρ : Measure (Fin 4 → Y))
    (pool : ∀ s, MeasurableSet s → β s ≠ 0 → ∃ i, ρ {w | w i ∈ s} ≠ 0)
    (ac : ∀ i, ρ.map (fun w => w i) ≪ β)
    (pair : ρ.map (fun w => (w 0,w 1)) ≪ β.prod β)
    (sync : ∀ (d : D) i j, ∀ᵐ w ∂ρ, l (w i) d = 0 → l (w j) d = 0)
    (good : ∀ᵐ w ∂ρ, Function.Injective (fun i => x (w i)) ∧
      ∀ d : D, ∃ b c : ℝ, ∀ i, l (w i) d = b + x (w i) * c) :
    Flags β x l := by
  intro B nz
  let S := face l B
  have ms : MeasurableSet S := face_ms _ _
  let T := {w : Fin 4 → Y | ∀ i, w i ∈ S}
  obtain ⟨i,hi⟩ := pool _ ms nz
  have nt : ρ T ≠ 0 := by
    suffices h : {w | w i ∈ S} ≤ᵐ[ρ] T from ((pos_iff_ne_zero.mpr hi).trans_le (measure_mono_ae h)).ne'
    have q (j : Fin 4) : ∀ᵐ w ∂ρ, w i ∈ S → w j ∈ S := by
      have all : ∀ᵐ w ∂ρ, ∀ d : {d // d ∈ B}, l (w i) d.val = 0 → l (w j) d.val = 0 := by
        have : Finite {d // d ∈ B} := B.finite_toSet.to_subtype
        exact ae_all_iff.mpr fun d => sync _ _ _
      filter_upwards [all] with w hw h d hd
      exact hw ⟨d,hd⟩ (h _ hd)
    filter_upwards [ae_all_iff.mpr q] with w hw he j
    exact hw j he
  refine ⟨ρ.restrict T,mt Measure.restrict_eq_zero.mp nt,fun j => ?_,?_,ae_restrict_of_ae good⟩
  · have a := (ac j).restrict S
    rw [Measure.restrict_map (measurable_pi_apply j) ms] at a
    exact (Measure.absolutelyContinuous_of_le (Measure.map_mono
      (Measure.restrict_mono_set (s := T) ρ (fun _ hw => hw j)) (measurable_pi_apply j))).trans a
  · rw [Measure.prod_restrict]
    have m := (measurable_pi_apply (X := fun _ : Fin 4 => Y) 0).prodMk (measurable_pi_apply 1)
    have a := pair.restrict (S ×ˢ S)
    rw [Measure.restrict_map m (ms.prod ms)] at a
    exact (Measure.absolutelyContinuous_of_le (Measure.map_mono
      (Measure.restrict_mono_set (s := T) (t := (fun w : Fin 4 → Y => (w 0,w 1)) ⁻¹' (S ×ˢ S)) ρ (fun _ hw => ⟨hw 0,hw 1⟩)) m)).trans a

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [BorelSpace Y] in
lemma Flags.rows (h : Flags β x l) (ne : β ≠ 0) : Rows β x l := by
  simpa [face] using h [] (by simpa [face] using ne)

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
     [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma Flags.project (h : Flags β x l) (d : D)
    (j : E →L[ℝ] D) (F : C(Y,E →L[ℝ] ℝ)) (eq : ∀ a e, F a e = l a (j e)) :
    Flags (β.restrict {y | l y d = 0}) x F := by
  intro B nz
  have m := face_ms F B
  have f : face F B ∩ {y | l y d = 0} = face l (d::B.map j) := by
    ext y
    simp [face,eq,and_comm]
  rw [Measure.restrict_apply m,f] at nz
  rw [Measure.restrict_restrict m,f]
  obtain ⟨ρ,n,a,b,hr⟩ := h _ nz
  refine ⟨ρ,n,a,b,?_⟩
  filter_upwards [hr] with w hw
  exact ⟨hw.1,fun e => by simp only [eq]; exact hw.2 (j e)⟩

end Mom101.Escape.Jet
