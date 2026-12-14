import EscapeFinite101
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


/-- The finite obstruction left by the continuum argument. No conditional
density or rank-frame selection, coefficient choice after the tolerance,
or extension of fitted columns to the initial table is assumed. -/
theorem Panel.terminal (p : Panel A ss tt f X Y W x y R d D)
    (h : Mom101.Escape.Jet.Chart x l P) (U V' : C(L,ℝ))
    (aff : ∀ s : Season A ss tt f, ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)),
      ∀ b : E, ∃ j k : ℝ, ∀ i, l (w i) b = j + x (w i) * k)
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
      (∃ G : Rect101.Shift.Pt → E, Measurable G ∧ ∀ᵐ w ∂γ, ∀ i,
        l (w i) (G (Pack.pos C w)) = V' (w i) - C.cross (w 0,w 1) * U (w i)) ∧
      (∀ ρ : Kernel Rect101.Shift.Pt (Fin 4 → L), ∀ [IsFiniteKernel ρ],
        volume ⊗ₘ ρ = γ.map (fun w => (Pack.pos C w,w)) →
        ∀ᵐ z ∂volume, ∀ (b : E) i j, ∀ᵐ w ∂ρ z, l (w i) b = 0 → l (w j) b = 0)) :
    ∃ (a b r : E) (u v c : ℝ) (i : Fin 4) (B : ℕ), 0 < B ∧
      ∀ ε : ℝ, 0 < ε → A.p (fun n =>
        (ss n).length * (ss n).length ≤ B * count (tt n) (fun q =>
          let z := quartet (f n) q i
          Box ε (U z - (l z a + u*y z + x z*(l z r + c*y z))) ∧
          Box ε (V' z - (l z b + v*y z + y z*(l z r + c*y z))))) := by
  obtain ⟨s,C,cn,cx,cy,line,K,hk,pair⟩ := p.cloud
  obtain ⟨ch,⟨G,mg,eq⟩,sync⟩ := bridge s C cn cx cy line K hk pair
  have sh : Mom101.Escape.Jet.Chart C.x l P := cx.symm ▸ h
  have sa : ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)),
      ∀ b : E, ∃ j k : ℝ, ∀ i, l (w i) b = j + C.x (w i) * k := by rw [cx]; exact aff s
  obtain ⟨a,b,r,u,v,c,i,hit⟩ := sh.quartet (s.γ : Measure (Fin 4 → L)) (by intro e; simpa [e] using (measure_univ (μ := (s.γ : Measure (Fin 4 → L)))))
    line K hk pair ch U V' G mg eq sa sync
  rw [cx,cy] at hit
  refine ⟨a,b,r,u,v,c,i,?_⟩
  exact p.contact s U.continuous V'.continuous
    (show Continuous (fun z => l z a + u*y z + x z*(l z r + c*y z)) by fun_prop)
    (show Continuous (fun z => l z b + v*y z + y z*(l z r + c*y z)) by fun_prop) hit

end
end Aperture101.Motion.Nimbus
