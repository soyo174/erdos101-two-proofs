import EscapeSelector101
import EscapeBranch101
import ApertureNimbusAffine101
import PaletteReach101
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

theorem Panel.pulse (p : Panel A ss tt f X Y W x y R d D)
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
    ∃ (a b r : E) (u v c : ℝ),
      Contact A ss tt (fun n => residue (X n) (Y n) (wave n)
        (fun i => l (f n i) a + u * Y n i)
        (fun i => l (f n i) b + v * Y n i)
        (fun i => l (f n i) r + c * Y n i)) := by
  have cl : Continuous (Function.uncurry fun w b => l w b) :=
    (l.continuous.comp continuous_fst).clm_apply continuous_snd
  have step := p.branch h U V' (fun s => p.affine_all s cl soft)
  obtain ⟨a,b,r,u,v,c,i,B,pb,e⟩ := step (fun s C cn cx cy line K hk hp => by
    obtain ⟨ch,comb⟩ := bridge s C cn cx cy line K hk hp
    exact ⟨ch,chart_selection C l U V' hk (hp 0 1 (by decide)).2
      (fun ρ _ hr => (comb ρ hr).1),fun ρ _ hr => (comb ρ hr).2⟩)
  refine ⟨a,b,r,u,v,c,side i,B,pb,fun ε ep => ?_⟩
  apply A.more (A.both (e ε ep) (A.both attrs (A.both p.labels p.gauge)))
  rintro n ⟨bound,uv,xy,g⟩
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply Hol.count_mono
  intro q hq fit
  have hm := in_sheet g.raw hq (side i)
  dsimp only [quartet] at fit
  rw [(uv _ hm).1,(uv _ hm).2,(xy _ hm).1,(xy _ hm).2] at fit
  exact fit

end
end Aperture101.Motion.Nimbus
