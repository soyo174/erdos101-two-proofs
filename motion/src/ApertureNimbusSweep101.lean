import ApertureNimbusSync101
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
open ProbabilityTheory
variable {G : E → Plane × L → ℝ} {θ α : ℝ} {a : ℝ≥0∞} {π : Row L → Plane}

omit [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem Cohering.sub {g h : Row L → Fin 4 → ℝ}
    (p : Cohering A tt f X g) (q : Cohering A tt f X h) :
    Cohering A tt f X (fun w i => g w i - h w i) := by
  intro ε ep
  apply A.more (A.both (p _ (half_pos ep)) (q _ (half_pos ep)))
  rintro n ⟨⟨S,s⟩,T,t⟩
  refine ⟨fun e => ((S e).1 - (T e).1, (S e).2 - (T e).2),?_⟩
  intro e m i
  dsimp only
  have a := abs_le.mp (s e m i)
  have b := abs_le.mp (t e m i)
  apply abs_le.mpr
  constructor <;> linarith

theorem Panel.crosswise (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    (ρ : Kernel Plane (Row L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (u.γ : Measure (Row L)).map (fun w => (C.rank (C.point (w 0,w 1)),w))) :
    ∀ᵐ z ∂volume, ∀ᵐ w ∂ρ z, C.cross (w 0,w 1) = tilt x y w := by
  have co : Measurable (fun w : Row L => C.cross (w 0,w 1)) :=
    C.mc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have me : Measurable (fun w : Row L => (C.rank (C.point (w 0,w 1)),w)) :=
    (C.mf.comp (C.mp.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))).prodMk measurable_id
  have joint : ∀ᵐ q ∂volume ⊗ₘ ρ, C.cross (q.2 0,q.2 1) = tilt x y q.2 := by
    rw [raw]
    refine (ae_map_iff me.aemeasurable (measurableSet_eq_fun (co.comp measurable_snd)
      ((tilt_continuous x y).measurable.comp measurable_snd))).mpr ?_
    filter_upwards [p.joint u] with w h
    exact congrArg Prod.fst (same_location C cx cy h.1)
  exact Measure.ae_ae_of_ae_compProd joint

theorem Panel.moving [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    (cl : Continuous (Function.uncurry l))
    (b : ∀ a, Foyer.Faint A ss tt X (fun n i => l (f n i) a)) (U V₀ : C(L,ℝ))
    (h : ∀ ε : ℝ, 0 < ε → A.p (fun n => ∃ S, Ripple.Near (tt n) (X n)
      (fun i => U (f n i)) (fun i => V₀ (f n i)) (W n) S ε))
    (ρ : Kernel (ℝ × ℝ) (Fin 4 → L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (u.γ : Measure (Fin 4 → L)).map
      (fun w => (C.rank (C.point (w 0,w 1)),w))) :
    ∀ᵐ z ∂volume, ∀ (a : E) i j, ∀ᵐ w ∂ρ z,
      l (w i) a = V₀ (w i) - C.cross (w 0,w 1) * U (w i) →
        l (w j) a = V₀ (w j) - C.cross (w 0,w 1) * U (w j) := by
  let G (a : E) (v : Plane × L) := l v.2 a - (V₀ v.2 - v.1.1 * U v.2)
  have c : Continuous (Function.uncurry G) := by
    have o : Continuous (fun q : E × Plane × L => l q.2.2 q.1) :=
      cl.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    exact o.sub (by fun_prop)
  have fast : Cohering A tt f X (fun w i => V₀ (w i) - tilt x y w * U (w i)) := by
    intro ε ep
    apply A.more (A.both p.placed (h ε ep))
    rintro n ⟨placed,S,s⟩
    refine ⟨S,fun e em i => ?_⟩
    have z : tilt x y (quartet (f n) e) = (W n e).1 :=
      congrArg Prod.fst (placed e em).2.2
    dsimp only
    rw [z]
    exact abs_le.mpr (s e em (side i))
  have test (a : E) : Cohering A tt f X (fun w i => G a (location x y w,w i)) :=
    (p.affine_form (fun t => l t a) (b a)).sub fast
  filter_upwards [p.crosswise u C cx cy ρ raw,p.sync_rule u C cx cy c test ρ raw] with z eq g
  intro a i j
  filter_upwards [eq,g a i j] with w k r
  rw [k]
  exact fun m => sub_eq_zero.mp (r (sub_eq_zero.mpr m))

end
end Aperture101.Motion.Nimbus
