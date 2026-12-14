import ApertureNimbusNormalize101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i j : Fin 4}

theorem ratio_small {a n B : ℕ} (p : 0 < B) (q : B * a < n) :
    (a : ℝ≥0∞) / n ≤ (B : ℝ≥0∞)⁻¹ := by
  have np : 0 < n := lt_of_le_of_lt (Nat.zero_le _) q
  rw [ENNReal.div_le_iff (by exact_mod_cast np.ne') (ENNReal.natCast_ne_top _),
    ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast p.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),mul_comm]
  exact_mod_cast q.le

omit [SecondCountableTopology L] in
theorem weak_none {μ : ProbabilityMeasure L}
    (p : Tendsto (fun n => empirical (ss n) (f n)) (asFilter A) (𝓝 μ))
    {g : L → ℝ} (c : Continuous g)
    (h : ∀ B : ℕ, 0 < B → ∃ ε : ℝ, 0 < ε ∧ A.p (fun n =>
      B * count (ss n) (fun i => Box ε (g (f n i))) < (ss n).length)) :
    (μ : Measure L) {a | g a = 0} = 0 := by
  by_contra r
  obtain ⟨B,l⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr r)
  have bp : 0 < B := by
    by_contra! u
    have z := Nat.eq_zero_of_le_zero u
    simp [z] at l
  obtain ⟨ε,ep,hit⟩ := h B bp
  have large : (B : ℝ≥0∞)⁻¹ < (μ : Measure L) {a | g a = 0} :=
    ENNReal.inv_lt_iff_inv_lt.mpr l
  let U := {a | -ε < g a ∧ g a < ε}
  have o : IsOpen U := (isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)
  have sub : {a | g a = 0} ⊆ U := fun a e => by
    change g a = 0 at e
    exact ⟨by linarith,by linarith⟩
  apply (not_le_of_gt large)
  refine (measure_mono sub).trans (weak_open p o ?_)
  filter_upwards [(eventual_iff _).mpr hit] with n z
  have np : 0 < (ss n).length := lt_of_le_of_lt (Nat.zero_le _) z
  rw [empirical_apply np _ o.measurableSet]
  refine ratio_small bp (lt_of_le_of_lt (Nat.mul_le_mul_left B ?_) z)
  exact Hol.count_mono _ (fun _ _ h => ⟨h.1.le,h.2.le⟩)

theorem Season.linear_null (u : Season A ss tt f)
    {m d : ℕ} {M : ℕ → V → Fin m → ℝ} (cl : Clean A ss M)
    (soft : ∀ j, Foyer.Faint A ss tt X (fun n i => M n i j)) (rp : 1 ≤ R) (dp : 0 < d)
    (size : ∀ B : ℕ, A.p (fun n => B ≤ (ss n).length))
    (good : A.p (fun n => Raw (ss n) (tt n) (X n) (Y n) (W n) R ∧ Strong (ss n) (tt n) d))
    (a : Fin m → ℝ) (live : ∃ j, a j ≠ 0) {g : L → ℝ} (c : Continuous g)
    (eq : A.p (fun n => ∀ i ∈ ss n, g (f n i) = Harp.dot (M n i) a)) :
    (u.ν : Measure L) {v | g v = 0} = 0 := by
  obtain ⟨law,cg,bar,cp⟩ := Entry101.real_interfaces V
  refine weak_none u.labels c fun B bp => ?_
  obtain ⟨ε,ep,h⟩ := cl.avoid law cg bar cp soft d B rp dp bp size good a live
  refine ⟨ε,ep,A.more (A.both eq h) ?_⟩
  rintro n ⟨v,w⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Hol.count_mono _ ?_)) w
  intro i y b
  rwa [v i y] at b

end
end Aperture101.Motion.Nimbus
