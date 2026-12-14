import EscapeGraph101
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Mom101.Escape

variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : ℕ → Measure X} {T : Measure X} [∀ j, IsFiniteMeasure (K j)] [IsFiniteMeasure T]
  {u : Test X} {F : C(X,E →L[ℝ] ℝ)} {b : Test X} {G : ℕ → E} {c : ℕ → ℝ} {d : ℝ}


omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure T] in
theorem On.zero {g : E} (h : On T u F b d g) : T {x | |u x| = 1} = 0 := by
  have v := ae_iff.mp (show ∀ᵐ x ∂T, |u x| ≠ 1 from h.interior.mono fun _ hx => hx.ne)
  simpa only [not_not] using v

omit [NormedSpace ℝ E] in
theorem bounded_piece [ProperSpace E]
    (h : ¬ Tendsto (fun n => ‖G n‖) atTop atTop) :
    ∃ g, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (G ∘ s) atTop (𝓝 g) := by
  rw [Filter.tendsto_atTop] at h
  obtain ⟨L,hL⟩ := not_forall.mp h
  have v : ∃ᶠ n in atTop, G n ∈ closedBall (0:E) L := by
    apply (not_eventually.mp hL).mono
    intro n hn
    simpa [mem_closedBall] using (not_le.mp hn).le
  obtain ⟨g,_,s,hs,l⟩ := (isCompact_closedBall (0:E) L).isSeqCompact.subseq_of_frequently_in v
  exact ⟨g,s,hs,l⟩

theorem dichotomy [ProperSpace E]
    (weak : ∀ f : Test X, Tendsto (fun j => ∫ x, f x ∂K j) atTop (𝓝 (∫ x, f x ∂T)))
    (onGraph : ∀ j, On (K j) u F b (c j) (G j)) (hc : Tendsto c atTop (𝓝 d))
    (span : Spans T F) :
    (T {x | |u x| = 1} = 0 ∧ ∃ g, Tendsto G atTop (𝓝 g) ∧ On T u F b d g) ∨
    (T {x | |u x| = 1} ≠ 0 ∧ Tendsto (fun j => ‖G j‖) atTop atTop ∧ Ends T u F) := by
  by_cases h : Tendsto (fun j => ‖G j‖) atTop atTop
  · have e := escape weak onGraph hc h
    exact .inr ⟨e.positive span,h,e⟩
  obtain ⟨g,s,hs,l⟩ := bounded_piece h
  have fin := finite (K := fun j => K (s j)) (G := G ∘ s)
    (fun f => (weak f).comp hs.tendsto_atTop) (fun j => onGraph (s j)) (hc.comp hs.tendsto_atTop) l
  refine .inl ⟨fin.zero,g,?_,fin⟩
  apply tendsto_of_subseq_tendsto
  intro ns hn
  have h' : ¬ Tendsto (fun j => ‖(G ∘ ns) j‖) atTop atTop := by
    intro h'
    have e := escape (K := fun j => K (ns j)) (G := G ∘ ns)
      (fun f => (weak f).comp hn) (fun j => onGraph (ns j)) (hc.comp hn) h'
    exact e.positive span fin.zero
  obtain ⟨k,v,hv,l'⟩ := bounded_piece (G := G ∘ ns) h'
  have hn' := hn.comp hv.tendsto_atTop
  have fin' := finite (K := fun j => K (ns (v j))) (G := G ∘ ns ∘ v)
    (fun f => (weak f).comp hn') (fun j => onGraph (ns (v j))) (hc.comp hn') l'
  rw [fin.unique span fin']
  exact ⟨v,l'⟩

omit [CompactSpace X] [IsFiniteMeasure T] in
theorem Spans.pull {β : Measure Y} {F : C(Y,E →L[ℝ] ℝ)}
    (p : C(X,Y)) (h : T.map p = β) (sp : Spans β F) : Spans T (F.comp p) := by
  intro e he
  apply sp
  rw [← h]
  exact (ae_map_iff p.continuous.measurable.aemeasurable
    (measurableSet_eq_fun (F.continuous.clm_apply continuous_const).measurable
      measurable_const)).mpr he

end Mom101.Escape
