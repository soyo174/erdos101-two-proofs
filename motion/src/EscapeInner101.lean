import EscapePush101
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {g : Pt → E}

variable [MeasurableSpace E] [BorelSpace E]

omit [ProperSpace E] [NormedSpace ℝ E] in
theorem tail (cp : IsCompact Q) (m : Measurable g) :
    Tendsto (fun n : ℕ => volume.real (Q ∩ {z | (n:ℝ) < ‖g z‖})) atTop (𝓝 0) := by
  let A (n : ℕ) := Q ∩ {z | (n:ℝ) < ‖g z‖}
  have e : ⋂ n, A n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖g x‖
    exact hn.not_ge (mem_iInter.mp hx n).2.le
  have mp (n) : NullMeasurableSet (A n) volume :=
    (cp.measurableSet.inter (measurableSet_lt measurable_const m.norm)).nullMeasurableSet
  have ap : Antitone A :=
    fun _ _ h _ hz => ⟨hz.1,lt_of_le_of_lt ((Nat.cast_le (α := ℝ)).mpr h) hz.2⟩
  have h := tendsto_measure_iInter_atTop mp ap
    ⟨0,ne_top_of_le_ne_top cp.measure_lt_top.ne (measure_mono inter_subset_left)⟩
  rw [e,measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

omit [ProperSpace E] [NormedSpace ℝ E] in
theorem Push.bounded (p : Push Q v g) (s : Push Q w g)
    (h : ∀ i j, Cross (v i) (w j)) (m : Measurable g)
    (cp : IsCompact Q) {K : Set Pt} (ck : IsCompact K) (ki : K ⊆ interior Q) :
    ∃ L : ℝ, ∀ᵐ z ∂area K, ‖g z‖ ≤ L := by
  obtain ⟨δ,hδ,bk⟩ := ck.exists_cthickening_subset_open isOpen_interior ki
  let d := δ/size v w
  have hd : 0 < d := div_pos hδ (size_pos v w)
  have pos : 0 < volume.real (closedBall (0:Pt) d) := ENNReal.toReal_pos
    (measure_closedBall_pos volume _ hd).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have u := (tail cp m).const_mul (weight v w)
  rw [mul_zero] at u
  obtain ⟨n,hn⟩ := (u.eventually (gt_mem_nhds pos)).exists
  let A := Q ∩ {z | (n:ℝ) < ‖g z‖}
  have ma : MeasurableSet A := cp.measurableSet.inter
    (measurableSet_lt measurable_const m.norm)
  obtain ⟨B,hB⟩ := s n
  obtain ⟨L,hL⟩ := p B
  have su (i : I) := ae_step (v i)
    (P := {z | z ∈ Q → B < ‖g z‖ → ∃ j, ∀ᵐ t : ℝ ∂volume,
      z + t • w j ∈ Q → (n:ℝ) < ‖g (z+t • w j)‖})
    ((ae_restrict_iff' cp.measurableSet).mp hB)
  have sub : K ⊆ Q := ki.trans interior_subset
  refine ⟨max L B,?_⟩
  filter_upwards [ae_restrict_mem ck.measurableSet,ae_restrict_of_ae (ae_all_iff.mpr su),
    ae_restrict_of_ae ((ae_restrict_iff' cp.measurableSet).mp hB),
    ae_restrict_of_ae ((ae_restrict_iff' cp.measurableSet).mp hL)] with z hz hz' zb zl
  by_contra! bad
  obtain ⟨i,h₁⟩ := zl (sub hz) (lt_of_le_of_lt (le_max_left _ _) bad)
  obtain ⟨j,_⟩ := zb (sub hz) (lt_of_le_of_lt (le_max_right _ _) bad)
  have inc : closedBall z (size v w*d) ⊆ Q := by
    rw [show size v w*d = δ from mul_div_cancel₀ _ (size_pos v w).ne']
    exact (closedBall_subset_cthickening hz _).trans (bk.trans interior_subset)
  have hy : dist z z < d := by simpa using hd
  apply (show weight v w * volume.real A < volume.real (closedBall (0:Pt) d) from hn).not_ge
  apply pay h z (ne_top_of_le_ne_top cp.measure_lt_top.ne (measure_mono inter_subset_left))
  let T (i : I × J) := pre (v i.1) (w i.2) z A
  have meas (i : I × J) : MeasurableSet (T i) := ma.preimage
    (measurable_const.add ((jump (v i.1) (w i.2)).continuous_of_finiteDimensional.measurable))
  have ok : MeasurableSet {t : Pt | t ∈ closedBall (0:Pt) d → ∃ i, t ∈ T i} := by
    convert! (show MeasurableSet (closedBall (0:Pt) d) from isClosed_closedBall.measurableSet).compl.union
      (MeasurableSet.iUnion meas) using 1
    ext
    simp [imp_iff_not_or]
  apply (Measure.ae_prod_iff_ae_ae ok).mpr
  filter_upwards [h₁,hz' i] with a ha pass
  · by_cases h₂ : ‖a‖ ≤ d
    · have enter := inc (size_step (v := v) (w := w) hd hy h₂
          (show ‖(0:ℝ)‖ ≤ d by simpa using hd.le) i j).1
      obtain ⟨k,q⟩ := pass enter (ha enter)
      filter_upwards [q] with b hb h
      rw [mem_closedBall,dist_zero_right,Prod.norm_def] at h
      have land := (size_step (v := v) (w := w) hd hy h₂ (max_le_iff.mp h).2 i k).2
      refine ⟨(i,k),?_⟩
      change z + (a • v i + b • w k) ∈ A
      rw [← add_assoc]
      exact ⟨inc land,hb (inc land)⟩
    exact Eventually.of_forall fun b h => by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def] at h
      exact False.elim (h₂ (max_le_iff.mp h).1)


variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {F : C(Y,E →L[ℝ] ℝ)}
  {a : Y → Pt} {R : Pt × Y → ℝ} {d : ℝ}

theorem Affine.local_bound (p : Affine Q β a F g R d) (mg : Measurable g)
    (sp : Spans β F) (x : Y → ℝ) (dif : ∀ t : ℝ, β {y | x y = t} = 0)
    (cr : ∀ i j, x i ≠ x j → Cross (a i) (a j))
    (cp : IsCompact Q) (bounded : ∃ N, ∀ t ∈ Q, ∀ y, ‖R (t,y)‖ ≤ N)
    {K : Set Pt} (ck : IsCompact K) (ki : K ⊆ interior Q) :
    ∃ L : ℝ, ∀ᵐ z ∂area K, ‖g z‖ ≤ L := by
  unfold Affine at p
  obtain ⟨A,hA⟩ := finite_kit sp p
  let u (i : ↥A) := i.val.val
  have avoid : ∀ᵐ y ∂β, ∀ i : ↥A, x (u i) ≠ x y := by
    refine ae_all_iff.mpr fun i => ?_
    exact (show ∀ᵐ y ∂β, x y ≠ x (u i) from
      ae_iff.mpr (by simpa only [not_not] using dif (x (u i)))).mono fun _ hy => hy.symm
  obtain ⟨B,hB⟩ := finite_kit sp (p.and avoid)
  let l (j : ↥B) := j.val.val
  have cross (i : ↥A) (j : ↥B) : Cross (a (u i)) (a (l j)) :=
    cr _ _ (j.val.property.2 i)
  have ps := Affine.push (a := a) (g := g) (d := d) (l := u) (F := F)
    cp.measurableSet hA bounded (fun i => i.val.property)
  have pt := Affine.push (a := a) (g := g) (d := d) (l := l) (F := F)
    cp.measurableSet hB bounded (fun j => j.val.property.1)
  exact ps.bounded pt cross mg cp ck ki

end Mom101.Escape
