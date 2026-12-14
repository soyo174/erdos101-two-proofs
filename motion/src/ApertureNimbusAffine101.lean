import ApertureNimbusResidual101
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
variable {E : Type} [TopologicalSpace E] [SecondCountableTopology E] [Nonempty E]
  {l : L → E → ℝ}
open TopologicalSpace

namespace Panel
variable (p : Panel A ss tt f X Y W x y R d D) (u : Season A ss tt f)
include p

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem affine_form (g : L → ℝ)
    (b : Foyer.Faint A ss tt X (fun n i => g (f n i))) :
    Cohering A tt f X (fun w i => g (w i)) := by
  intro ε ep
  apply A.more (A.both p.regular (b.2 ε ep))
  rintro n ⟨_,S,h⟩
  exact ⟨S,fun e em i => abs_le.mpr (h e em (side i))⟩

theorem affine_all (cl : Continuous (Function.uncurry l))
    (b : ∀ a, Foyer.Faint A ss tt X (fun n i => l (f n i) a)) :
    ∀ᵐ w ∂(u.γ : Measure (Fin 4 → L)), ∀ a, ∃ b c : ℝ, ∀ i, l (w i) a = b + x (w i)*c := by
  have cont (a : E) : Continuous (fun w : Row L => fun i => l (w i) a) :=
    continuous_pi fun i => cl.comp (show Continuous (fun w : Row L => (w i,a)) by fun_prop)
  have step (n : ℕ) := p.miss_zero u (cont (denseSeq E n))
    (p.affine_form (fun t => l t (denseSeq E n)) (b (denseSeq E n)))
  filter_upwards [p.joint u,ae_all_iff.mpr step] with v q h
  intro a
  refine linear_of_miss q.1.inj ?_
  intro i
  have t (j : Fin 4) : Continuous (fun e => l (v j) e) :=
    cl.comp (continuous_const.prodMk continuous_id)
  refine (denseRange_denseSeq E).induction_on
    (p:=fun z => miss (fun k => x (v k)) (fun k => l (v k) z) i = 0) a ?_ (fun n => h n i)
  unfold miss
  exact isClosed_eq (by fun_prop) continuous_const

theorem motion (U V₀ : C(L,ℝ))
    (b : ∀ ε : ℝ, 0 < ε → A.p (fun n => ∃ S, Ripple.Near (tt n) (X n)
      (fun i => U (f n i)) (fun i => V₀ (f n i)) (W n) S ε)) :
    ∀ᵐ w ∂(u.γ : Measure (Fin 4 → L)), ∃ b c : ℝ, ∀ i,
      V₀ (w i) - tilt x y w * U (w i) = b + x (w i)*c := by
  let g := fun w : Row L => fun i => V₀ (w i) - tilt x y w * U (w i)
  have cont : Continuous g := continuous_pi fun _ => by unfold g; fun_prop
  have coh : Cohering A tt f X g := by
    intro ε ep
    apply A.more (A.both p.placed (b ε ep))
    rintro n ⟨h,S,s⟩
    refine ⟨S,fun e em i => ?_⟩
    have z : tilt x y (quartet (f n) e) = (W n e).1 :=
      congrArg Prod.fst (h e em).2.2
    unfold g
    rw [z]
    exact abs_le.mpr (s e em (side i))
  filter_upwards [p.joint u,p.miss_zero u cont coh] with v h a
  exact linear_of_miss h.1.inj a

end Panel

end
end Aperture101.Motion.Nimbus
