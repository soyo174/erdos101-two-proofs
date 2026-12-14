import EscapeContact101
import ApertureNimbusJoint101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i : Fin 4} {x y : C(L,ℝ)} {d : ℕ}

/-- The role and the density constant are chosen before all tolerances. -/
lemma Panel.contact (p : Panel A ss tt f X Y W x y R d D)
    (s : Season A ss tt f)
    {a b c e : L → ℝ} (ma : Continuous a) (mb : Continuous b)
    (mc : Continuous c) (me : Continuous e)
    (hit : 0 < (s.γ : Measure (Fin 4 → L)) {w | a (w i) = c (w i) ∧ b (w i) = e (w i)}) :
    ∃ B : ℕ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → A.p (fun n =>
      (ss n).length * (ss n).length ≤ B * count (tt n) (fun q =>
        let z := quartet (f n) q i
        Box ε (a z - c z) ∧ Box ε (b z - e z))) := by
  obtain ⟨k,hk,q⟩ := Mom101.Escape.Jet.contact s.rows ma mb mc me hit
  refine ⟨D*k,Nat.mul_pos p.positive hk,fun ε he => (eventual_iff _).mp ?_⟩
  filter_upwards [(eventual_iff _).mpr p.length,(eventual_iff _).mpr p.dense,q ε he]
    with n hn hd good
  let S := {w : Fin 4 → L | Box ε (a (w i)-c (w i)) ∧ Box ε (b (w i)-e (w i))}
  have mm (g : (Fin 4 → L) → ℝ) (mg : Continuous g) : MeasurableSet {w | Box ε (g w)} :=
    (measurableSet_le measurable_const mg.measurable).inter
      (measurableSet_le mg.measurable measurable_const)
  have ms : MeasurableSet S :=
    (mm _ ((ma.sub mc).comp (continuous_apply i))).inter
      (mm _ ((mb.sub me).comp (continuous_apply i)))
  change (↑k : ℝ≥0∞)⁻¹ < (empirical (tt n) (quartet (f n)) : Measure (Fin 4 → L)) S at good
  rw [empirical_apply hn _ ms] at good
  rw [pow_two] at hd
  rw [Nat.mul_assoc]
  exact hd.trans (Nat.mul_le_mul_left _ (le_of_not_gt fun h =>
    (not_le_of_gt good) (ratio_small hk h)))

end
end Aperture101.Motion.Nimbus
