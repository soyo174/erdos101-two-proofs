import RectIncline101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

private theorem half_shear (m : ℕ) {p q : Pt} (hp : |p.1|=1)
    (hq : |q.1|≤1) (h : (m:ℝ)*|wedge p q|≤1/2) :
    ∃ k : ℤ, ‖shear m k p‖ ≤ 1 ∧ ‖shear m k q‖ ≤ 1 := by
  let a := (m:ℝ)*p.2/p.1
  let k := ⌊a+1/2⌋
  have near : |a-k| ≤ 1/2 := abs_le.mpr (by
    dsimp [k]; constructor <;> linarith [Int.floor_le (a+1/2), Int.lt_floor_add_one (a+1/2)])
  have ne : p.1 ≠ 0 := abs_pos.mp (by rw [hp]; exact one_pos)
  have e : (m:ℝ)*p.2 = a*p.1 := (div_mul_cancel₀ _ ne).symm
  have h₁ : |(m:ℝ)*p.2-(k:ℝ)*p.1| ≤ 1/2 := by
    rw [e,← sub_mul,abs_mul,hp,mul_one]
    exact near
  have h₂ : |(m:ℝ)*q.2-(k:ℝ)*q.1| ≤ 1 := by
    rw [←one_mul |(m:ℝ)*q.2-(k:ℝ)*q.1|,←hp,←abs_mul,
      show p.1*((m:ℝ)*q.2-(k:ℝ)*q.1)=(m:ℝ)*wedge p q+
        ((m:ℝ)*p.2-(k:ℝ)*p.1)*q.1 by unfold wedge;ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul]
    linarith only [hp,h,(mul_le_of_le_one_right (abs_nonneg _) hq).trans h₁]
  refine ⟨k,?_,?_⟩
  · change ‖(p.1,(m:ℝ)*p.2-(k:ℝ)*p.1)‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hp.le (by linarith)
  change ‖(q.1,(m:ℝ)*q.2-(k:ℝ)*q.1)‖ ≤ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hq h₂

theorem incline_pair (m : ℕ) {p q : Pt} (hp : ‖p‖=1) (hq : ‖q‖=1)
    (h : (m:ℝ)*|wedge p q|≤1/2) :
    ∃ j, ‖incline m j p‖ ≤ 1 ∧ ‖incline m j q‖ ≤ 1 := by
  simp only [Prod.norm_def,Real.norm_eq_abs] at hp hq
  rcases le_total |p.2| |p.1| with s|s
  · obtain ⟨k,g,j⟩ := half_shear m ((max_eq_left s).symm.trans hp) ((le_max_left _ _).trans hq.le) h
    exact ⟨(false,k),g,j⟩
  have w : wedge p.swap q.swap = -wedge p q := by simp [wedge]
  have h' : (m:ℝ)*|wedge p.swap q.swap|≤1/2 := by rwa [w,abs_neg]
  obtain ⟨k,g,j⟩ := half_shear m ((max_eq_right s).symm.trans hp) ((le_max_right _ _).trans hq.le) h'
  exact ⟨(true,k),g,j⟩

theorem angle_bound (M : Pt ≃L[ℝ] Pt) (x y : ℝ) :
    |wedge (ray M x) (ray M y)| ≤
      2 * ‖M.toContinuousLinearMap‖ * ‖M.symm.toContinuousLinearMap‖ * |y-x| := by
  let p := M.symm (axis x)
  let q := M.symm (axis y)
  let v := ray M y
  have pos : 0<‖p‖ := norm_pos_iff.mpr (ray_ne M x)
  have k : 1 ≤ ‖M.toContinuousLinearMap‖*‖p‖ := by
    refine le_trans ?_ (M.toContinuousLinearMap.le_opNorm p)
    change 1 ≤ ‖M (M.symm (axis x))‖
    rw [M.apply_symm_apply]
    simp [axis]
  have eq : ‖p‖ • ray M x = p := smul_inv_smul₀ pos.ne' p
  have sub : wedge (p-q) v = ‖p‖ * wedge (ray M x) v := by
    have qz : q.1*v.2=q.2*v.1 := by
      change q.1*(‖q‖⁻¹*q.2)=q.2*(‖q‖⁻¹*q.1)
      ring
    have t : wedge p v = ‖p‖ * wedge (ray M x) v := by
      conv_lhs => rw [←eq]
      simp [wedge];ring
    rw [←t]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub]
    linarith
  have val : |wedge (p-q) v| ≤ 2*‖p-q‖ := by
    have v₁ : |v.1|≤1 := by simpa [v,ray_norm] using norm_fst_le v
    have v₂ : |v.2|≤1 := by simpa [v,ray_norm] using norm_snd_le v
    rw [two_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) v₂).trans
      (by simpa using norm_fst_le (p-q))) ((mul_le_of_le_one_right (abs_nonneg _) v₁).trans
      (by simpa using norm_snd_le (p-q)))
  have bd : ‖p-q‖ ≤ ‖M.symm.toContinuousLinearMap‖ * |y-x| := by
    dsimp [p,q]
    rw [←map_sub]
    refine (M.symm.toContinuousLinearMap.le_opNorm _).trans_eq ?_
    congr 1
    rw [show axis x-axis y=(0,y-x) by ext <;> simp [axis]; ring]
    simp [Prod.norm_def]
  rw [sub,abs_mul,abs_of_pos pos] at val
  have u := mul_le_mul_of_nonneg_right k (abs_nonneg (wedge (ray M x) v))
  have w := mul_le_mul_of_nonneg_left (val.trans (mul_le_mul_of_nonneg_left bd (by norm_num))) (norm_nonneg M.toContinuousLinearMap)
  change |wedge (ray M x) v| ≤ _
  linarith only [u,w]

theorem aim (M : Pt ≃L[ℝ] Pt) :
    ∃ d : ℕ, 0 < d ∧ ∀ x y : ℝ, x ≠ y → ∃ m : ℕ, 0 < m ∧ 1 ≤ (d:ℝ)*m*|y-x| ∧
      ∃ j, ‖incline m j (ray M x)‖ ≤ 1 ∧ ‖incline m j (ray M y)‖ ≤ 1 := by
  let c := 2 * ‖M.toContinuousLinearMap‖ * ‖M.symm.toContinuousLinearMap‖
  have cn : 0 ≤ c := by unfold c; positivity
  obtain ⟨d,hd⟩ := exists_nat_ge (4*c+1)
  have dp : 0 < (d:ℝ) := by linarith
  refine ⟨d,by exact_mod_cast dp,?_⟩
  intro x y h
  let l := |y-x|
  have lp : 0 < l := abs_pos.mpr (sub_ne_zero.mpr h.symm)
  have p := mul_pos dp lp
  let m := ⌈((d:ℝ)*l)⁻¹⌉₊
  have mp : 0 < m := Nat.ceil_pos.mpr (inv_pos.mpr p)
  have u : 1 ≤ (d:ℝ)*m*l := by
    rw [mul_comm (d:ℝ),mul_assoc]
    exact (inv_le_iff_one_le_mul₀ p).mp (Nat.le_ceil _)
  refine ⟨m,mp,u,?_⟩
  rcases eq_or_ne m 1 with eq|ne
  · have e (a : ℝ) : ‖incline m (false,0) (ray M a)‖ ≤ 1 := by
      change ‖((ray M a).1,(m:ℝ)*(ray M a).2-(0:ℤ)*(ray M a).1)‖ ≤ 1
      simp [eq,ray_norm]
    exact ⟨(false,0),e _,e _⟩
  apply incline_pair m (ray_norm _ _) (ray_norm _ _)
  have two : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have lt : (m:ℝ) < ((d:ℝ)*l)⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr p.le)
  have lte : (m:ℝ)*((d:ℝ)*l) ≤ 2 := by
    have b : (m:ℝ)/2 ≤ ((d:ℝ)*l)⁻¹ := by linarith
    have a := mul_le_mul_of_nonneg_right b p.le
    rw [inv_mul_cancel₀ p.ne'] at a
    linarith
  have e : 4*c ≤ d := by linarith
  apply (mul_le_mul_of_nonneg_left (angle_bound M x y) (Nat.cast_nonneg m)).trans
  change (m:ℝ) * (c*l) ≤ _
  linarith [mul_le_mul_of_nonneg_left e (mul_nonneg (Nat.cast_nonneg m) lp.le)]


end
end Rect101.Shift.Cut.Sight.Cloud
