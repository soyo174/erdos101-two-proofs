import EscapePulse101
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

omit [CompactSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
     [Nonempty L] in
lemma Panel.height_soft (p : Panel A ss tt f X Y W x y R d D) :
    Foyer.Faint A ss tt X Y := by
  let Q : ℕ → V → Fin 0 → ℝ := fun _ _ _ => 0
  exact Foyer.faint_facade (m := 0) (MM := Q) p.gauge (fun j => Fin.elim0 j) 2

theorem Panel.noRemote (p : Panel A ss tt f X Y W x y R d D)
    (h : Mom101.Escape.Jet.Chart x l P) (U V' : C(L,ℝ))
    (wave : ℕ → Mode V ℝ)
    (attrs : A.p (fun n => ∀ i ∈ ss n, U (f n i) = (wave n).u i ∧ V' (f n i) = (wave n).v i))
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
        recurrent l (fun w i => V' (w i) - C.cross (w 0,w 1) * U (w i)) ρ ∧
        ∀ᵐ z ∂volume, ∀ (b : E) i j, ∀ᵐ w ∂ρ z, l (w i) b = 0 → l (w j) b = 0)) :
    ¬ Remote A ss tt X Y wave := by
  intro no
  obtain ⟨a,b,r,u,v,c,hit⟩ := p.pulse h U V' wave attrs soft bridge
  have join (q : E) (w : ℝ) :
      Foyer.Faint A ss tt X (fun n i => l (f n i) q + w * Y n i) := by
    have e := Burst.Meter.faint_join p.height_soft (soft q) w
    simpa only [mul_comm w,add_comm] using e
  exact no _ _ _ (join a u) (join b v) (join r c) hit

end
end Aperture101.Motion.Nimbus
