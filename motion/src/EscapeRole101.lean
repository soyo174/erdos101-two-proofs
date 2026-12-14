import EscapeOne101
import EscapeWard101
import ApertureNimbusSweep101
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

open ProbabilityTheory Mom101.Escape.Jet Rect101
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace L]
    {l : C(L,E →L[ℝ] ℝ)} {P : Rect101.Shift.Pt →L[ℝ] E}


open Burst.Meter (residue Contact Remote)
open Ridge.Compression (Mode)
open Meridian (name)

theorem Panel.role (p : Panel A ss tt f X Y W x y R d D)
    (h : Mom101.Escape.Jet.Chart x l P) (U V' : C(L,ℝ))
    (wave : ℕ → Mode V ℝ)
    (attrs : A.p (fun n => ∀ i ∈ ss n, U (f n i) = (wave n).u i ∧ V' (f n i) = (wave n).v i))
    (near : Foyer.Flicker A ss tt X W wave)
    (soft : ∀ a, Foyer.Faint A ss tt X (fun n i => l (f n i) a))
    (bridge : ∀ s : Season A ss tt f, ∀ C : Cloud L,
      C.ν = s.ν → C.x = x → C.y = y →
      let γ : Measure (Fin 4 → L) := s.γ
      (∀ᵐ w ∂γ, Pack.orient C w) →
      ∀ K : ℝ, C.K ≤ K →
      (∀ i j : Fin 4, i ≠ j →
        let η := γ.map (two i j)
        η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
        η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume) →
      (∀ᵐ z ∂γ.map (Pack.pos C),
        Nonempty (Rect101.Shift.Cut.Sight.Chart C.rank z)) ∧
      (∀ ρ : Kernel Rect101.Shift.Pt (Fin 4 → L), ∀ [IsFiniteKernel ρ],
        volume ⊗ₘ ρ = γ.map (fun w => (Pack.pos C w,w)) →
        0 < volume {z | ∃ a : ENNReal, 0 < a ∧ ∀ ε : ℝ, 0 < ε →
          ∃ b : E, a ≤ ρ z {w | |l (w 0) b - (V' (w 0) - C.cross (w 0,w 1) * U (w 0))| ≤ ε}})) :
    ¬ Remote A ss tt X Y wave := by
  refine p.ward h U V' wave attrs soft ?_
  have cl : Continuous (Function.uncurry (fun w b => l w b)) :=
    (l.continuous.comp continuous_fst).clm_apply continuous_snd
  have q (ε : ℝ) (ep : 0 < ε) : A.p (fun n => ∃ S, Ripple.Near (tt n) (X n)
      (fun i => U (f n i)) (fun i => V' (f n i)) (W n) S ε) := by
    apply A.more (A.both p.gauge (A.both attrs (near.2 _ ep)))
    rintro n ⟨g,e,S,b⟩
    refine ⟨S,fun w hw j => ?_⟩
    have m := e _ (in_sheet g.raw hw j)
    dsimp only
    rw [m.1,m.2]
    exact b w hw j
  intro s C cn cx cy γ line K hk hp
  obtain ⟨ch,piece⟩ := bridge s C cn cx cy line K hk hp
  refine ⟨ch,fun ρ _ hr => one_recurrent (i := 0) ?_ (p.moving s C cx cy cl soft U V' q ρ hr)
    (piece ρ hr)⟩
  exact (V'.continuous.measurable.comp (measurable_pi_apply _)).sub
    ((C.mc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
      (U.continuous.measurable.comp (measurable_pi_apply _)))

end
end Aperture101.Motion.Nimbus
