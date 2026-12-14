import RectSight101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight

open Motion
abbrev I := Set.Icc (-1:ℝ) 1

def squash (x : ℝ) : I :=
  ⟨x/(1+|x|),by
    have u : 0 < 1+|x| := by positivity
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos u,div_le_iff₀ u]
    linarith⟩

theorem squash_cont : Continuous squash := by
  apply Continuous.subtype_mk
  exact continuous_id.div (continuous_const.add continuous_id.abs)
    (fun x => ne_of_gt (by simpa only [id] using add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg x)))

theorem squash_bound (a b : ℝ) : Dist.dist (squash a) (squash b) ≤ 2*|a-b| := by
  have pa : 0 < 1+|a| := by positivity
  have pb : 0 < 1+|b| := by positivity
  rw [Subtype.dist_eq,Real.dist_eq]
  change |a/(1+|a|) - b/(1+|b|)| ≤ _
  rw [div_sub_div _ _ pa.ne' pb.ne',abs_div,abs_of_pos (mul_pos pa pb),
    div_le_iff₀ (mul_pos pa pb),show a*(1+|b|)-(1+|a|)*b =
    (a-b)*(1+|b|) + (|b|-|a|)*b by ring]
  have ab : abs (|b| - |a|) ≤ |a-b| := by rw [abs_sub_comm];exact abs_abs_sub_abs_le_abs_sub _ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos pb]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ab (abs_nonneg b))).trans ?_
  nlinarith [mul_nonneg (abs_nonneg (a-b)) (abs_nonneg a),
    mul_nonneg (abs_nonneg (a-b)) (mul_nonneg (abs_nonneg a) (abs_nonneg b)),abs_nonneg (a-b)]

structure Redraw (A : Type) [MeasurableSpace A] {Φ : Pt → Pt} {z : Pt}
    (C : Chart Φ z) (r : ℕ → ℝ) where
  U : A → ℝ
  raw : ℕ → A × Pt → ℝ
  declared : ℕ → A → ℝ
  um : Measurable U
  rm : ∀ n, Measurable (raw n)
  dm : ∀ n, Measurable (declared n)
  H : ℕ → ℝ
  hH : ∀ n, 0 < H n
  K : ℝ
  kp : 0 ≤ K
  cap : ∀ n a, |U a| * |C.h (r n)| ≤ K*H n

namespace Redraw
variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {Φ : Pt → Pt} {z o : Pt} {C : Chart Φ z} {r : ℕ → ℝ} (R : Redraw A C r)

def actual (o : Pt) (n : ℕ) (a : A) (x : Pt) : A × I :=
  (a,squash ((R.raw n (a,z+r n • (x-o)) + C.h (r n)*R.U a*(C.M (x-o)).1)/R.H n))
def predicted (n : ℕ) (a : A) : A × I :=
  (a,squash ((R.declared n a - C.p.1*R.U a)/R.H n))
def valid [MeasurableSpace J] (P : Fiber A J) (R : Redraw A C r) (n : ℕ) (i : A × ℝ) :=
  ∃ q,Φ q = P.Γ i ∧ R.raw n (i.1,P.Γ i) = R.declared n i.1 - q.1 * R.U i.1
omit [MetricSpace A] [BorelSpace A] in
theorem mp (n : ℕ) : Measurable (R.predicted n) :=
  measurable_id.prodMk (squash_cont.measurable.comp
    (((R.dm n).sub (measurable_const.mul R.um)).div_const _))
omit [MetricSpace A] [BorelSpace A] in
theorem ma (o : Pt) (n : ℕ) : Measurable (fun p : A × Pt => R.actual o n p.1 p.2) := by
  have u : Continuous (fun x : Pt => z+r n • (x-o)) := by fun_prop
  have v : Continuous (fun x : Pt => (C.M (x-o)).1) := by fun_prop
  exact measurable_fst.prodMk (squash_cont.measurable.comp
    ((((R.rm n).comp (measurable_fst.prodMk (u.measurable.comp measurable_snd))).add
    ((measurable_const.mul (R.um.comp measurable_fst)).mul
    (v.measurable.comp measurable_snd))).div_const _))

variable [MeasurableSpace J] {P : Fiber A J}
omit [BorelSpace A] in
theorem calibrated (hr : ∀ n, 0 < r n) {n : ℕ} {i : A × ℝ} (v : valid P R n i)
    (h : 0 < C.h (r n)) {ε : ℝ} (he : 0 ≤ ε)
    (a : ∀ q, ‖Φ q-z‖ ≤ 1*r n →
      ‖(C.h (r n))⁻¹ • (q-C.p) - C.M ((r n)⁻¹ • (Φ q-z))‖ ≤ ε)
    (hi : P.Γ i ∈ Metric.closedBall z (r n)) :
    Dist.dist (R.actual o n i.1 ((focus z o r hr n).atX (P.Γ i))) (R.predicted n i.1) ≤
      2 * (R.K * ε) := by
  obtain ⟨q,e,w⟩ := v
  have nrm : ‖Φ q-z‖ ≤ 1*r n := by
    rw [e,one_mul,←dist_eq_norm]; exact Metric.mem_closedBall.mp hi
  have d := (norm_fst_le _).trans (a q nrm)
  rw [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,Prod.fst_sub,e,Real.norm_eq_abs] at d
  rw [actual,predicted,Prod.dist_eq,dist_self]
  refine max_le (mul_nonneg (by norm_num) (mul_nonneg R.kp he)) ?_
  change Dist.dist (squash ((R.raw n (i.1,(focus z o r hr n).atW
    ((focus z o r hr n).atX (P.Γ i))) + C.h (r n)*R.U i.1*
      (C.M ((focus z o r hr n).atX (P.Γ i)-o)).1) / R.H n))
    (squash ((R.declared n i.1-C.p.1*R.U i.1)/R.H n)) ≤ _
  rw [Zoom.wx,w]
  simp only [Zoom.atX,focus,add_sub_cancel_left]
  refine (squash_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← sub_div,abs_div,abs_of_pos (R.hH _),div_le_iff₀ (R.hH _)]
  let y := (C.M ((r n)⁻¹ • (P.Γ i-z))).1
  have eq : R.declared n i.1 - q.1 * R.U i.1 + C.h (r n) * R.U i.1 * y -
      (R.declared n i.1 - C.p.1 * R.U i.1) =
      -(R.U i.1 * C.h (r n)) * ((C.h (r n))⁻¹ * (q.1-C.p.1) - y) := by
    field_simp
    ring
  rw [eq,abs_mul,abs_neg,abs_mul,mul_right_comm R.K]
  exact mul_le_mul (R.cap n _) d (abs_nonneg _) (mul_nonneg R.kp (R.hH _).le)

omit [BorelSpace A] in
theorem tolerance (P : Fiber A J) (o : Pt) (hr : ∀ n, 0 < r n)
    (sr : Tendsto r atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n i, valid P R n i → P.Γ i ∈ Metric.closedBall z (r n) →
      Dist.dist (R.actual o n i.1 ((focus z o r hr n).atX (P.Γ i))) (R.predicted n i.1) ≤ b n := by
  let S (n : ℕ) := {d | ∃ i, valid P R n i ∧ P.Γ i ∈ Metric.closedBall z (r n) ∧
    d = Dist.dist (R.actual o n i.1 ((focus z o r hr n).atX (P.Γ i))) (R.predicted n i.1)}
  have np (n : ℕ) : 0 ≤ sSup (S n) :=
    Real.sSup_nonneg (by rintro _ ⟨_,_,_,rfl⟩; exact dist_nonneg)
  have th : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sr,Eventually.of_forall hr⟩
  refine ⟨fun n => sSup (S n),Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    let q := ε/(2*(R.K+1))
    have den : 0 < 2*(R.K+1) := by linarith [R.kp]
    have pq : 0 < q := div_pos he den
    filter_upwards [th.eventually C.pos,th.eventually (C.approx 1 q pq)] with n hp ha
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (np _)]
    have hl : 2*(R.K*q) < ε := by
      have e : q*(2*(R.K+1)) = ε := div_mul_cancel₀ _ den.ne'
      linarith
    refine (Real.sSup_le ?_ (mul_nonneg (by norm_num) (mul_nonneg R.kp pq.le))).trans_lt hl
    rintro _ ⟨i,v,u,rfl⟩
    exact R.calibrated hr v hp pq.le ha u
  · intro n i v u
    refine le_csSup (s := S n) ⟨2,?_⟩ ⟨i,v,u,rfl⟩
    rintro _ ⟨i,_,_,rfl⟩
    rw [actual,predicted,Prod.dist_eq,dist_self]
    refine max_le (by norm_num) ?_
    exact (show ∀ a b : I, Dist.dist a b ≤ 2 from fun a b => by
      rw [Subtype.dist_eq,Real.dist_eq,abs_le]
      constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]) _ _

end Redraw
end Sight
end
end Rect101.Shift.Cut
