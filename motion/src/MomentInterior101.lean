import MomentSequence101
import Mathlib.Topology.MetricSpace.Thickening

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Mom101

variable {Z : Type*} [MetricSpace Z] {Q : Set Z}

def ramp (Q : Set Z) (n : ℕ) (z : Z) :=
  min (max (n * Metric.infDist z Qᶜ - 1) 0) 1

lemma ramp_bd (Q : Set Z) (n : ℕ) (z : Z) : ramp Q n z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

lemma ramp_lip (Q : Set Z) (n : ℕ) (x y : Z) :
    |ramp Q n x - ramp Q n y| ≤ n * dist x y := by
  have abs_min_sub_min_le_abs (a b c : ℝ) : |min a c - min b c| ≤ |a-b| := by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (a-b))]
      using abs_min_sub_min_le_max a c b c
  unfold ramp
  refine (abs_min_sub_min_le_abs _ _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have a := Metric.infDist_le_infDist_add_dist (s := Qᶜ) (x := x) (y := y)
  have b := Metric.infDist_le_infDist_add_dist (s := Qᶜ) (x := y) (y := x)
  rw [dist_comm y x] at b
  rw [abs_le]
  constructor <;> linarith only [a,b]

lemma ramp_support (Q : Set Z) (n : ℕ) : tsupport (ramp Q n) ⊆ Q := by
  have c : IsClosed {z | (1:ℝ) ≤ n * Metric.infDist z Qᶜ} :=
    isClosed_le continuous_const (continuous_const.mul (Metric.continuous_infDist_pt _))
  have s : Function.support (ramp Q n) ⊆ {z | (1:ℝ) ≤ n * Metric.infDist z Qᶜ} := by
    intro z hz
    change (1:ℝ) ≤ n * Metric.infDist z Qᶜ
    by_contra h
    exact hz (by simp [ramp, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))])
  intro z hz
  have t : (1:ℝ) ≤ n * Metric.infDist z Qᶜ := closure_minimal s c hz
  by_contra k
  rw [Metric.infDist_zero_of_mem (show z ∈ Qᶜ from k),mul_zero] at t
  exact one_ne_zero (le_antisymm t zero_le_one)

variable [MeasurableSpace Z] [BorelSpace Z] {m : Measure Z} [IsFiniteMeasure m]

theorem ramp_tail (o : IsOpen Q) (nq : Qᶜ.Nonempty) (full : ∀ᵐ z ∂m, z ∈ Q) :
    Tendsto (fun n => ∫ z, ‖(1 : ℝ) - ramp Q n z‖ ∂m) atTop (𝓝 0) := by
  have z : (∫ _x, (0:ℝ) ∂m) = 0 := by simp
  rw [← z]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (continuous_const.sub ((((continuous_const.mul (Metric.continuous_infDist_pt Qᶜ)).sub
      continuous_const).max continuous_const).min continuous_const)).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (ramp_bd Q n y).2)]
    exact sub_le_self _ (ramp_bd Q n y).1
  · filter_upwards [full] with y hy
    have δ := (o.isClosed_compl.notMem_iff_infDist_pos nq).mp (not_not.mpr hy)
    have l := tendsto_natCast_atTop_atTop.atTop_mul_const δ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.eventually (eventually_ge_atTop 2)] with k hk
    have hb : 1 ≤ (k:ℝ) * Metric.infDist y Qᶜ - 1 := by linarith
    rw [ramp, min_eq_right (hb.trans (le_max_left _ _)), sub_self, norm_zero]


theorem unweight (o : IsOpen Q) (nq : Qᶜ.Nonempty) (full : ∀ᵐ z ∂m, z ∈ Q)
    {F : ℕ → Z → ℝ} {f : Z → ℝ} {B : ℝ}
    (b : ∀ j, Bdd m B (F j)) (d : Bdd m B f)
    (weak : ∀ w : Z → ℝ, tsupport w ⊆ Q → (∀ z, |w z| ≤ 1) →
      (∀ k : ℝ, ∃ L ≥ k, ∀ x y, |w x - w y| ≤ L * dist x y) →
      Tendsto (fun j => ∫ z, w z * F j z ∂m) atTop (𝓝 (∫ z, w z * f z ∂m))) :
    Tendsto (fun j => ∫ z, F j z ∂m) atTop (𝓝 (∫ z, f z ∂m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have p : 0 < ε/3 := by linarith
  obtain ⟨n,hn⟩ := ((tendsto_order.mp ((ramp_tail o nq full).mul_const B)).2
    (ε/3) (by simpa using p)).exists
  have cw : Continuous (ramp Q n) :=
    (((continuous_const.mul (Metric.continuous_infDist_pt Qᶜ)).sub
      continuous_const).max continuous_const).min continuous_const
  have ib (z : Z) : |ramp Q n z| ≤ 1 := by
    rw [abs_of_nonneg (ramp_bd Q n z).1]
    exact (ramp_bd Q n z).2
  have iw : Integrable (ramp Q n) m := (integrable_const (1:ℝ)).mono'
    cw.aestronglyMeasurable (Eventually.of_forall fun z => by simpa using ib z)
  have lip (k : ℝ) : ∃ L ≥ k, ∀ x y, |ramp Q n x - ramp Q n y| ≤ L * dist x y :=
    ⟨max k n, le_max_left _ _, fun x y => (ramp_lip Q n x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  have w := weak (ramp Q n) (ramp_support Q n) ib lip
  filter_upwards [Metric.tendsto_nhds.mp w _ p] with j hj
  rw [Real.dist_eq] at hj ⊢
  have a := ((b j).norm_err (integrable_const 1) iw).trans_lt hn
  have c := (d.norm_err (integrable_const 1) iw).trans_lt hn
  simp only [one_mul] at a c
  rw [abs_sub_comm] at c
  have g := abs_sub_le (∫ z, ramp Q n z * F j z ∂m) (∫ z, ramp Q n z * f z ∂m) (∫ z, f z ∂m)
  exact (abs_sub_le _ (∫ z, ramp Q n z * F j z ∂m) _).trans_lt
    (by linarith only [a,c,g,hj])


omit [MetricSpace Z] [BorelSpace Z] [IsFiniteMeasure m] in
theorem Bdd.minor {a b c d : Z → ℝ} {B C D E : ℝ}
    (x : Bdd m B a) (y : Bdd m C b) (u : Bdd m D c) (v : Bdd m E d) :
    Bdd m (B*E+C*D) (fun z => a z * d z - b z * c z) := by
  refine ⟨(x.meas.mul v.meas).sub (y.meas.mul u.meas), ?_⟩
  filter_upwards [x.bd,y.bd,u.bd,v.bd] with z ha hb hc hd
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul ha hd (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb))

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

theorem Law.interior (o : IsOpen Q) (nq : Qᶜ.Nonempty) (full : ∀ᵐ z ∂m, z ∈ Q)
    (R : Frame X) {F : ℕ → Law m X} {L : Law m X}
    (bounds : ∀ f, ∃ B : ℝ, (∀ j, Bdd m B ((F j).pick f)) ∧ Bdd m B (L.pick f))
    (tests : ∀ f g : Test X, ∀ w : Z → ℝ, tsupport w ⊆ Q → (∀ z, |w z| ≤ 1) →
      (∀ k : ℝ, ∃ D ≥ k, ∀ x y, |w x - w y| ≤ D * dist x y) →
      Tendsto (fun j => ∫ z, w z * ((F j).pick (R.u * f) z * (F j).pick (R.v * g) z -
        (F j).pick (R.v * f) z * (F j).pick (R.u * g) z) ∂m)
        atTop (𝓝 (∫ z, w z * (L.pick (R.u * f) z * L.pick (R.v * g) z -
          L.pick (R.v * f) z * L.pick (R.u * g) z) ∂m))) :
    DivCurl R F L := by
  intro f g
  obtain ⟨_,x,x'⟩ := bounds (R.u*f)
  obtain ⟨_,y,y'⟩ := bounds (R.v*f)
  obtain ⟨_,a,a'⟩ := bounds (R.u*g)
  obtain ⟨_,b,b'⟩ := bounds (R.v*g)
  exact unweight o nq full (fun j => (x j).minor (y j) (a j) (b j))
    (x'.minor y' a' b') (tests f g)

end Mom101

