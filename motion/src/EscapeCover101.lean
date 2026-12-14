import EscapeRays101
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

def jump (a b : Pt) : Pt →ₗ[ℝ] Pt where
  toFun t := t.1 • a + t.2 • b
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]

theorem jump_ok {a b : Pt} (h : Cross a b) : LinearMap.det (jump a b) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
  apply eq_bot_iff.mpr
  intro x hx
  have z := LinearMap.mem_ker.mp hx
  have z1 := congrArg Prod.fst z
  have z2 := congrArg Prod.snd z
  simp [jump] at z1 z2
  exact zero_of_ortho (a := (a.1,b.1)) (b := (a.2,b.2)) (x := x) (y := 0)
    (by simpa [Cross,mul_comm a.2 b.1] using h)
    (by simpa using z1) (by simpa using z2)

def weight (v : I → Pt) (w : J → Pt) :=
  ∑ i : I × J, |(LinearMap.det (jump (v i.1) (w i.2)))⁻¹|

def pre (a b z : Pt) (B : Set Pt) := (fun t => z + jump a b t) ⁻¹' B

theorem pre_measure {a b : Pt} (z : Pt) {B : Set Pt} (h : Cross a b) :
    volume (pre a b z B) = ENNReal.ofReal |(LinearMap.det (jump a b))⁻¹| * volume B := by
  change volume (jump a b ⁻¹' ((fun t => z + t) ⁻¹' B)) = _
  rw [Measure.addHaar_preimage_linearMap volume (jump_ok h),measure_preimage_add]

theorem pay (h : ∀ i j, Cross (v i) (w j)) (z : Pt) {B : Set Pt}
    (fin : volume B ≠ ∞) {A : Set Pt}
    (p : ∀ᵐ x ∂volume, x ∈ A → ∃ i : I × J, x ∈ pre (v i.1) (w i.2) z B) :
    volume.real A ≤ weight v w * volume.real B := by
  let T (i : I × J) := pre (v i.1) (w i.2) z B
  have m : volume A ≤ volume (⋃ i, T i) :=
    measure_mono_ae (p.mono fun _ hx m => mem_iUnion.mpr (hx m))
  have i : ∀ j, volume (T j) ≠ ∞ := fun j => by
    unfold T
    rw [pre_measure z (h _ _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin
  have f := (measure_iUnion_fintype_le (μ := volume) T).trans_lt
    (ENNReal.sum_lt_top.mpr (fun j _ => (i j).lt_top))
  refine (ENNReal.toReal_mono f.ne m).trans ((measureReal_iUnion_fintype_le T).trans ?_)
  unfold weight
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => by
    unfold T
    rw [measureReal_def,pre_measure z (h _ _),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl)


def size (v : I → Pt) (w : J → Pt) := 1 + ∑ i, ‖v i‖ + ∑ j, ‖w j‖

theorem size_pos (v : I → Pt) (w : J → Pt) : 0 < size v w := by
  unfold size
  positivity

theorem size_step {r : ℝ} (hr : 0 < r) {y z : Pt} (hy : dist z y < r) {a b : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (i : I) (j : J) :
    z + a • v i ∈ closedBall y (size v w*r) ∧
    z + a • v i + b • w j ∈ closedBall y (size v w*r) := by
  have hi : ‖v i‖ ≤ ∑ k, ‖v k‖ :=
    Finset.single_le_sum (f := fun k => ‖v k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖w j‖ ≤ ∑ k, ‖w k‖ :=
    Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h₁ := dist_triangle (z + a • v i) z y
  have h₂ := dist_triangle (z + a • v i + b • w j) (z + a • v i) y
  rw [dist_eq_norm_sub _ z,add_sub_cancel_left,norm_smul] at h₁
  rw [dist_eq_norm_sub _ (z + a • v i),add_sub_cancel_left,norm_smul] at h₂
  have u := mul_le_mul ha hi (norm_nonneg _) hr.le
  have q := mul_le_mul hb hj (norm_nonneg _) hr.le
  have e := mul_nonneg (norm_nonneg b) (norm_nonneg (w j))
  rw [mem_closedBall,mem_closedBall,size]
  constructor <;> linarith

theorem Rays.second (r : Rays Ω S v) (s : Rays Ω S w)
    {B : Set Pt} (m : MeasurableSet B) (su : S ⊆ B) {z y : Pt} {d : ℝ}
    (hz : z ∈ S) (hd : 0 < d) (hy : dist z y < d)
    (inc : closedBall y (size v w*d) ⊆ Ω) :
    ∀ᵐ t : Pt ∂volume, t ∈ closedBall (0:Pt) d →
      ∃ i : I × J, t ∈ pre (v i.1) (w i.2) z (B ∩ closedBall y (size v w*d)) := by
  let A := B ∩ closedBall y (size v w*d)
  let T (i : I × J) := pre (v i.1) (w i.2) z A
  have meas (i : I × J) : MeasurableSet (T i) := (m.inter isClosed_closedBall.measurableSet).preimage
    (measurable_const.add ((jump (v i.1) (w i.2)).continuous_of_finiteDimensional.measurable))
  have ok : MeasurableSet {t : Pt | t ∈ closedBall (0:Pt) d → ∃ i, t ∈ T i} := by
    convert! (show MeasurableSet (closedBall (0:Pt) d) from isClosed_closedBall.measurableSet).compl.union
      (MeasurableSet.iUnion meas) using 1
    ext
    simp [imp_iff_not_or]
  obtain ⟨i,u⟩ := r z hz
  apply (Measure.ae_prod_iff_ae_ae ok).mpr
  filter_upwards [u] with a ha
  obtain ⟨j,_⟩ := s z hz
  · by_cases h₂ : ‖a‖ ≤ d
    · obtain ⟨k,q⟩ := s _ (ha (inc (size_step (v := v) (w := w) hd hy h₂ (show ‖(0:ℝ)‖ ≤ d by simpa using hd.le) i j).1))
      filter_upwards [q] with b hb h
      rw [mem_closedBall,dist_zero_right,Prod.norm_def] at h
      have g := (size_step (v := v) (w := w) hd hy h₂ (max_le_iff.mp h).2 i k).2
      refine ⟨(i,k),?_⟩
      change z + (a • v i + b • w k) ∈ A
      rw [← add_assoc]
      exact ⟨su (hb (inc g)),g⟩
    exact Eventually.of_forall fun b h => by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def] at h
      exact False.elim (h₂ (max_le_iff.mp h).1)

end Mom101.Escape
