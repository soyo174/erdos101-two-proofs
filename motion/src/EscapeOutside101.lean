import EscapeFlags101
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
omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
lemma Flags.outside (h : Flags β x l) (p : Chart x l P)
    {d : D} (hd : d ≠ 0) (m : β {y | l y d = 0} ≠ 0) :
    d ∉ LinearMap.range P.toLinearMap := by
  rintro ⟨v,e⟩
  change P v = d at e
  have s : face l [d] = {y | l y d = 0} := by ext; simp [face]
  have q := h [d] (by rwa [s])
  rw [s] at q
  have ms : MeasurableSet {y | l y d = 0} := by rw [←s]; exact face_ms l [d]
  obtain ⟨a,b,ne,u,w⟩ := q.witness (ae_restrict_mem ms)
  change l a d = 0 at u
  change l b d = 0 at w
  rw [←e,p,lvl] at u w
  have z : v.1 = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination u - w
  have f : v = 0 := Prod.ext z (by simpa [z] using u)
  exact hd (e.symm.trans (by rw [f,map_zero]))

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [BorelSpace Y] in
lemma Chart.escape (p : Chart x l P) (bad : ¬ Diffuse β l P) :
    ∃ n : ℕ, ∃ d ∈ sphere (0 : D) 1, (↑n : ENNReal)⁻¹ ≤ β {y | l y d = 0} := by
  unfold Diffuse at bad
  push Not at bad
  obtain ⟨d,hd,r,hr⟩ := bad
  let e := d - r • P t
  have ne : e ≠ 0 := sub_ne_zero.mpr (hd r)
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hr
  refine ⟨n,‖e‖⁻¹ • e,?_,hn.le.trans (measure_mono ?_)⟩
  · simp [norm_smul,ne]
  · intro y he
    change l y d = r at he
    change l y (_ • e) = 0
    rw [map_smul,show e = d - r • P t from rfl,map_sub,map_smul,p.last,he]
    simp

omit [MeasurableSpace D] [BorelSpace D] in
theorem splitters (P : Pt →L[ℝ] D) :
    ∃ b : ℕ → (D →L[ℝ] ℝ), (∀ n v, b n (P v) = 0) ∧
      ∀ d ∉ LinearMap.range P.toLinearMap, ∃ n, b n d ≠ 0 := by
  have : FiniteDimensional ℝ D := .of_locallyCompactSpace ℝ
  let J : Type := {e : (D →L[ℝ] ℝ) // ∀ v, e (P v) = 0}
  have : Nonempty J := ⟨0,by simp⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq J n).val,
    fun n => (TopologicalSpace.denseSeq J n).property,fun d hd => ?_⟩
  obtain ⟨f,nf,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hd inferInstance
  have h : ∀ v, f (P v) = 0 := by
    intro v
    have ht : f (P v) ∈ Submodule.map f (LinearMap.range P.toLinearMap) :=
      ⟨P v,⟨v,rfl⟩,rfl⟩
    rwa [hf,Submodule.mem_bot] at ht
  have c : Continuous (fun e : J => (e : D →L[ℝ] ℝ) d) := continuous_subtype_val.clm_apply continuous_const
  exact (TopologicalSpace.denseRange_denseSeq J).exists_mem_open
    (isOpen_ne_fun c continuous_const) ⟨⟨LinearMap.toContinuousLinearMap f,h⟩,nf⟩

theorem Chart.stop {κ : Kernel Pt Y} [IsFiniteKernel κ] {m : Measure Pt}
    (p : Chart x l P) (flags : ∀ᵐ z ∂m, Flags (κ z) x l)
    (h : ∀ f : Pt → D, Measurable f → ∀ e : D →L[ℝ] ℝ, (∀ v, e (P v) = 0) →
      e ≠ 0 → ∀ᵐ z ∂m, e (f z) ≠ 0 → κ z {y | l y (f z) = 0} = 0) :
    ∀ᵐ z ∂m, Diffuse (κ z) l P := by
  choose f mf hf using fun n : ℕ =>
    trap_pick l κ (↑n : ENNReal)⁻¹ _ (isCompact_sphere (0 : D) 1)
  obtain ⟨e,he,split⟩ := splitters P
  have a (n j : ℕ) : ∀ᵐ z ∂m, e j (f n z) ≠ 0 → κ z {y | l y (f n z) = 0} = 0 := by
    by_cases ne : e j = 0
    · simp [ne]
    exact h _ (mf n) _ (he j) ne
  filter_upwards [flags,ae_all_iff.mpr (fun n => ae_all_iff.mpr (a n))] with z fl good
  by_contra b
  obtain ⟨n,hn⟩ := p.escape b
  obtain ⟨u,v⟩ := hf n z hn
  have pos : κ z {y | l y (f n z) = 0} ≠ 0 :=
    ((ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)).trans_le v).ne'
  have ne : f n z ≠ 0 := by intro e; simp [e] at u
  obtain ⟨j,hj⟩ := split _ (fl.outside p ne pos)
  exact pos (good n j hj)

end Mom101.Escape.Jet
