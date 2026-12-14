import ApertureNimbusAtom101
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

/-- A sequence of physical panels in one normalization. The extra observables
on the compact label space are unrestricted. -/
structure Panel (A : Ultra) (ss : ℕ → List V) (tt : ℕ → List (Quad V))
    (f : ℕ → V → L) (X Y : ℕ → V → ℝ) (W : ℕ → Quad V → ℝ × ℝ)
    (x y : C(L,ℝ)) (R : ℝ) (d D : ℕ) where
  original : ℕ → V → ℝ
  marks : ℕ → Quad V → ℝ × ℝ
  scale : ℕ → ℝ
  rp : 1 ≤ R
  dp : 0 < d
  large : ∀ B : ℕ, A.p (fun n => B ≤ (ss n).length)
  gauge : A.p (fun n => Gauge (ss n) (tt n) (X n) (original n) (marks n)
    R (scale n) (Y n) (W n))
  strong : A.p (fun n => Strong (ss n) (tt n) d)
  dense : A.p (fun n => (ss n).length^2 ≤ D * (tt n).length)
  labels : A.p (fun n => ∀ a ∈ ss n, x (f n a) = X n a ∧ y (f n a) = Y n a)

namespace Panel
variable (p : Panel A ss tt f X Y W x y R d D)
include p

section
omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L]

theorem regular : A.p (fun n => Raw (ss n) (tt n) (X n) (Y n) (W n) R ∧
    Strong (ss n) (tt n) d) :=
  A.more (A.both p.gauge p.strong) fun _ h => ⟨h.1.raw,h.2⟩

theorem length : A.p (fun n => 0 < (tt n).length) := by
  apply A.more p.gauge
  intro n h
  obtain ⟨e,z,_⟩ := h.base
  exact List.length_pos_of_mem z

theorem positive : 0 < D := by
  obtain ⟨_,g,h⟩ := Ultra.exists_at (A.both (p.large 1) p.dense)
  exact Nat.pos_of_mul_pos_right ((Nat.pow_pos g).trans_le h)

end

theorem clean (u : Season A ss tt f) (a b c : ℝ) (live : b ≠ 0 ∨ c ≠ 0) :
    (u.ν : Measure L) {v | a+b*x v+c*y v = 0} = 0 := by
  let zero : Fin 0 → ℝ := fun _ => 0
  refine u.linear_null (clean_plane Entry101.real_supremum p.gauge)
    (faint_facade (m:=0) p.gauge (fun j => Fin.elim0 j)) p.rp p.dp p.large
    p.regular (trio a b c zero) ?_ (g:=fun v => a+b*x v+c*y v)
    (by fun_prop) ?_
  · rcases live with h|h
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  apply A.more p.labels
  intro n h i m
  rw [(h i m).1,(h i m).2,Burst.Meter.facade_dot]
  simp [Harp.dot,Variation.tot]

theorem atomless (u : Season A ss tt f) :
    (∀ a, (u.ν : Measure L) {v | x v = a} = 0) ∧
    (∀ a b, (u.ν : Measure L) {v | y v = a*x v+b} = 0) := by
  constructor
  · intro a
    refine measure_mono_null ?_ (p.clean u (-a) 1 0 (Or.inl one_ne_zero))
    intro v h
    change x v = a at h
    simp [h]
  intro a b
  refine measure_mono_null ?_ (p.clean u (-b) (-a) 1 (Or.inr one_ne_zero))
  intro v h
  change y v = _ at h
  change -b + -a * x v + 1 * y v = 0
  linarith

theorem chart [CompactSpace L] (u : Season A ss tt f) :
    ∃ C : Cloud L, C.ν = u.ν ∧ C.x = x ∧ C.y = y := by
  obtain ⟨v,h⟩ := p.atomless u
  refine ⟨⟨u.ν,inferInstance,x,y,y.continuous.measurable,v,h,1+‖x‖₊,?_,?_⟩,rfl,rfl,rfl⟩
  · simp
  intro a
  rw [← Real.norm_eq_abs]
  exact (x.norm_coe_le_norm a).trans (by simp)

end Panel

end
end Aperture101.Motion.Nimbus
