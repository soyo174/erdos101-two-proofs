import ApertureNimbusJoint101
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
variable {x y : C(L,ℝ)} {d : ℕ}
open Burst.Meter (facade trio)

/-- The 2 by 2 determinant with the first mark held fixed. -/
def miss (X Z : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (Z i - Z 0)*(X 1-X 0) - (Z 1-Z 0)*(X i-X 0)

theorem miss_small {X Z : Fin 4 → ℝ} {ε a b : ℝ}
    (hx : ∀ i, |X i| ≤ R) (hz : ∀ i, |Z i - (a*X i+b)| ≤ ε) (i : Fin 4) :
    |miss X Z i| ≤ 8*R*ε := by
  let h := fun j => Z j - (a*X j+b)
  have m (j : Fin 4) : |h j - h 0| ≤ 2*ε :=
    (abs_sub _ _).trans ((add_le_add (hz j) (hz 0)).trans_eq (two_mul ε).symm)
  have t (j : Fin 4) : |X j-X 0| ≤ 2*R :=
    (abs_sub _ _).trans ((add_le_add (hx j) (hx 0)).trans_eq (two_mul R).symm)
  have mt (i j : Fin 4) : |(h i-h 0)*(X j-X 0)| ≤ 2*ε*(2*R) := by
    rw [abs_mul]
    exact mul_le_mul (m i) (t j) (abs_nonneg _) ((abs_nonneg _).trans (m i))
  have e : miss X Z i = (h i-h 0)*(X 1-X 0) - (h 1-h 0)*(X i-X 0) := by
    unfold miss h
    ring
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add (mt i 1) (mt 1 i)).trans_eq (by ring))

theorem linear_of_miss {X Z : Fin 4 → ℝ} (inj : Function.Injective X)
    (h : ∀ i, miss X Z i = 0) : ∃ b c : ℝ, ∀ i, Z i = b + X i*c := by
  have nz : X 1 - X 0 ≠ 0 := sub_ne_zero.mpr (inj.ne (by decide))
  let c := (Z 1-Z 0)/(X 1-X 0)
  refine ⟨Z 0-X 0*c,c,?_⟩
  intro i
  have q := h i
  unfold miss at q
  unfold c
  field_simp
  linarith

omit [MetricSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem ae_zero_of_all {g : L → ℝ} {μ : Measure L}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ v ∂μ, |g v| ≤ ε) :
    ∀ᵐ v ∂μ,g v = 0 := by
  have z (k : ℕ) := h (1 / (k+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr z] with v p
  by_contra n
  obtain ⟨k,w⟩ := exists_nat_one_div_lt (abs_pos.mpr n)
  exact (not_lt_of_ge (p k)) w

def Cohering (A : Ultra) (tt : ℕ → List (Quad V)) (f : ℕ → V → L)
    (X : ℕ → V → ℝ) (g : Row L → Fin 4 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → A.p (fun n => ∃ S : Quad V → ℝ × ℝ, ∀ e ∈ tt n, ∀ i,
    |g (quartet (f n) e) i - ((S e).1 * X n (name (side i) e) + (S e).2)| ≤ ε)

theorem Panel.miss_zero (p : Panel A ss tt f X Y W x y R d D) (u : Season A ss tt f)
    {g : Row L → Fin 4 → ℝ} (c : Continuous g) (a : Cohering A tt f X g) :
    ∀ᵐ v ∂(u.γ : Measure (Row L)), ∀ i, miss (fun j => x (v j)) (g v) i = 0 := by
  apply ae_all_iff.mpr
  intro i
  apply ae_zero_of_all
  intro ε ep
  have rp := p.rp
  have b : 0 < 8*R := by linarith
  let δ := ε/(8*R)
  have small := a δ (div_pos ep b)
  have h : IsClosed {v : Row L | |miss (fun j => x (v j)) (g v) i| ≤ ε} :=
    isClosed_le (by unfold miss;fun_prop) continuous_const
  refine weak_closed u.rows h ?_
  filter_upwards [(eventual_iff _).mpr (A.both p.length p.regular), (eventual_iff _).mpr p.labels,
    (eventual_iff _).mpr small] with n hn r s
  obtain ⟨S,q⟩ := s
  have eq : 8*R*δ=ε := mul_div_cancel₀ _ b.ne'
  refine ⟨hn.1,fun e em => ?_⟩
  have l (j) := in_sheet hn.2.1 em (side j)
  apply le_trans _ eq.le
  apply miss_small (a:=(S e).1) (b:=(S e).2)
  · intro j
    rw [quartet,(r _ (l j)).1]
    exact abs_le.mpr (hn.2.1.bx _ (l j))
  · intro j
    change |g _ j - ((S e).1 * x (f n (name (side j) e)) + _)| ≤ _
    rw [(r _ (l j)).1]
    exact q e em j

end
end Aperture101.Motion.Nimbus
