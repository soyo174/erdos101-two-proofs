import RectCombine101

/-! The counting measure on the time pieces is not normalized.
Collapsing the active bands recovers the original physical law exactly. -/
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology
noncomputable section

variable {A : Type} [MeasurableSpace A] {N : ℕ}

abbrev Idx (N : ℕ) (A : Type) := Fin N × A
abbrev Path (N : ℕ) (A : Type) := Idx N A × ℝ

def drop (i : Path N A) : A × ℝ := (i.1.2,i.2)
def lo (i : Idx N A) : ℝ := (i.1.val:ℝ)/N
def hi (i : Idx N A) : ℝ := ((i.1.val:ℝ)+1)/N
def active (N : ℕ) (A : Type) := {x : Path N A | x.2 ∈ Ioc (lo x.1) (hi x.1)}

omit [MeasurableSpace A] in
theorem indices (i : Idx N A) : 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1 := by
  have p : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt i.1.isLt
  unfold lo hi
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) p.le,
    (div_le_one p).mpr (by exact_mod_cast i.1.isLt)⟩

theorem drop_meas : Measurable (drop : Path N A → _) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

theorem lo_meas : Measurable (lo : Idx N A → _) :=
  (measurable_of_countable (fun i : Fin N => (i.val:ℝ)/N)).comp measurable_fst

theorem hi_meas : Measurable (hi : Idx N A → _) :=
  (measurable_of_countable (fun i : Fin N => ((i.val:ℝ)+1)/N)).comp measurable_fst

theorem active_meas : MeasurableSet (active N A) :=
  (measurableSet_lt (lo_meas.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hi_meas.comp measurable_fst))

abbrev law (ν : Measure A) :=
  (ν.prod (volume : Measure ℝ)).restrict {p | p.2 ∈ Ioc (0:ℝ) 1}

instance (ν : Measure A) [IsFiniteMeasure ν] : IsFiniteMeasure (law ν) := by
  constructor
  have v : {p : A × ℝ | p.2 ∈ Ioc (0:ℝ) 1} = univ ×ˢ Ioc (0:ℝ) 1 := by ext; simp
  unfold law
  rw [Measure.restrict_apply_univ,v,Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_Ioc_lt_top.ne.lt_top)

abbrev pieces (N : ℕ) (ν : Measure A) : Measure (Idx N A) :=
  (Measure.count : Measure (Fin N)).prod ν

abbrev clock (N : ℕ) (ν : Measure A) :=
  (pieces N ν).prod (volume : Measure ℝ)

variable (ν : Measure A) [IsFiniteMeasure ν]
omit [IsFiniteMeasure ν] in
theorem sliced (hN : 0 < N) {E : Set (A × ℝ)} (hE : MeasurableSet E) :
    (∑ i : Fin N, ν.prod volume
      (E ∩ {p | p.2 ∈ Ioc ((i.val:ℝ)/N) (((i.val:ℝ)+1)/N)})) = law ν E := by
  have p : 0 < (N:ℝ) := by exact_mod_cast hN
  let m := ν.prod (volume : Measure ℝ)
  let S (a b : ℝ) := E ∩ {p | p.2 ∈ Ioc a b}
  have aux (k : ℕ) :
      (∑ i ∈ Finset.range k, m (S ((i:ℝ)/N) (((i:ℝ)+1)/N))) = m (S 0 ((k:ℝ)/N)) := by
    induction k with
    | zero =>
      have e : S 0 0 = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun _ h => h.2.1.not_ge h.2.2
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, e, measure_empty]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ,← measure_union]
      · have h : S 0 ((k:ℝ)/N) ∪ S ((k:ℝ)/N) (((k:ℝ)+1)/N) = S 0 (((k:ℝ)+1)/N) := by
          unfold S
          have t := Ioc_union_Ioc_eq_Ioc (show 0 ≤ (k:ℝ)/N by positivity)
            (show (k:ℝ)/N ≤ ((k:ℝ)+1)/N from div_le_div_of_nonneg_right (by linarith) p.le)
          rw [← inter_union_distrib_left]
          congr 1
          exact congrArg (fun q : Set ℝ => Prod.snd ⁻¹' q) t
        rw [h]
      · exact disjoint_left.mpr fun _ a b => (not_lt_of_ge a.2.2) b.2.1
      · exact hE.inter (measurableSet_Ioc.preimage measurable_snd)
  have t := aux N
  rw [div_self p.ne'] at t
  unfold law
  rw [Measure.restrict_apply hE]
  exact (Fin.sum_univ_eq_sum_range (fun i => m (S ((i:ℝ)/N) (((i:ℝ)+1)/N))) N).trans t

theorem preserve (hN : 0 < N) :
    MeasurePreserving drop ((clock N ν).restrict (active N A)) (law ν) := by
  refine ⟨drop_meas,?_⟩
  ext E hE
  let S := {x : Fin N × A × ℝ | x.2 ∈ E ∧
    x.2.2 ∈ Ioc ((x.1.val:ℝ)/N) (((x.1.val:ℝ)+1)/N)}
  have hS : MeasurableSet S :=
    (hE.preimage measurable_snd).inter ((measurableSet_lt
      ((measurable_of_countable (fun i : Fin N => (i.val:ℝ)/N)).comp measurable_fst)
      (measurable_snd.comp measurable_snd)).inter (measurableSet_le
        (measurable_snd.comp measurable_snd)
        ((measurable_of_countable (fun i : Fin N => ((i.val:ℝ)+1)/N)).comp measurable_fst)))
  rw [Measure.map_apply drop_meas hE,Measure.restrict_apply (hE.preimage drop_meas)]
  refine ((measurePreserving_prodAssoc (Measure.count : Measure (Fin N)) ν
    (volume : Measure ℝ)).measure_preimage hS.nullMeasurableSet).trans ?_
  rw [Measure.prod_apply hS,lintegral_count,tsum_fintype]
  exact sliced ν hN hE

def split (N : ℕ) (f : A × ℝ → ℝ) : Path N A → ℝ :=
  (active N A).indicator (f ∘ drop)

variable {ν}
theorem split_int (hN : 0 < N) {f : A × ℝ → ℝ} (hf : Integrable f (law ν)) :
    Integrable (split N f) (clock N ν) :=
  (integrable_indicator_iff active_meas).mpr
    ((preserve ν hN).integrable_comp_of_integrable hf)

theorem split_sum (hN : 0 < N) {f : A × ℝ → ℝ} (hf : Integrable f (law ν)) :
    (∫ i, split N f i ∂clock N ν) = ∫ u, f u ∂law ν := by
  have pm := preserve ν hN
  have hi := hf.aestronglyMeasurable
  rw [← pm.map_eq] at hi
  unfold split
  simp only [integral_indicator active_meas, Function.comp_apply]
  rw [← integral_map pm.measurable.aemeasurable hi,
    pm.map_eq]

theorem split_test (hN : 0 < N) {f g : A × ℝ → ℝ}
    (h : Integrable (fun u => g u * f u) (law ν)) :
    (∫ i, g (drop i) * split N f i ∂clock N ν) = ∫ u, g u * f u ∂law ν := by
  refine Eq.trans (integral_congr_ae ?_) (split_sum hN h)
  apply Eventually.of_forall
  intro i
  by_cases hi : i ∈ active N A
  · simp only [split,indicator_of_mem hi,Function.comp_apply]
  · simp only [split,indicator_of_notMem hi,mul_zero]

theorem split_window (hN : 0 < N) {f : A × ℝ → ℝ}
    (h : Integrable f (law ν)) {E : Set (A × ℝ)} (he : MeasurableSet E) :
    (∫ i in drop ⁻¹' E, split N f i ∂clock N ν) = ∫ u in E, f u ∂law ν := by
  rw [← integral_indicator (he.preimage drop_meas), ← integral_indicator he]
  refine Eq.trans (integral_congr_ae ?_) (split_sum hN (h.indicator he))
  apply Eventually.of_forall
  intro i
  by_cases hi : i ∈ active N A <;> by_cases he' : drop i ∈ E <;>
    simp [split,hi,he']

end
end Rect101.Shift.Cut
