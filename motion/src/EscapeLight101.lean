import EscapeNever101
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

open Burst.Meter (leadIn spoke faint_feature)
variable {m : ℕ}

open Burst.Meter (facade trio Checkpoint leadIn_eta facade_dot leadIn_dot)

theorem Panel.light (p : Panel A ss tt f X Y W x y R d D) (s : Season A ss tt f)
    (U V' : C(L,ℝ))
    (wave : ℕ → Mode V ℝ)
    (attrs : A.p (fun n => ∀ i ∈ ss n, U (f n i) = (wave n).u i ∧ V' (f n i) = (wave n).v i))
    (near : Foyer.Flicker A ss tt X W wave)
    (remote : Remote A ss tt X Y wave)
    (Z : Fin m → C(L,ℝ)) (B : ℕ → V → Fin m → ℝ)
    (be : A.p (fun n => ∀ i ∈ ss n, ∀ j, Z j (f n i) = B n i j))
    (columns : ∀ j, Foyer.Faint A ss tt X (fun n i => B n i j))
    {η : ℝ} (ep : 0 < η)
    (check : A.p (fun n => Checkpoint (ss n) (facade (X n) (Y n) (B n)) η))
    (C : Cloud L) (cn : C.ν = s.ν) (cx : C.x = x) (cy : C.y = y)
    (line : ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)), Pack.orient C w)
    (K : ℝ) (hk : C.K ≤ K)
    (hp : ∀ i j : Fin 4, i ≠ j →
      let η := (s.γ : Measure (Fin 4 → L)).map (two i j)
      η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
      η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume)
    (ρ : Kernel Rect101.Shift.Pt (Fin 4 → L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (s.γ : Measure (Fin 4 → L)).map (fun w => (Pack.pos C w,w))) :
    ∀ᵐ z ∂volume, ∀ (a : Fin (m+2) → ℝ) (c : ℝ), (a ≠ 0 ∨ c ≠ 0) →
      ρ z {w | ray x Z (w 0) a + (V' (w 0) - C.cross (w 0,w 1) * U (w 0)) * c = 0} = 0 := by
  have soft := p.ray_soft Z B be columns
  have drop := p.never s (ray_chart x Z) U V' wave attrs remote soft C cx cy line K hk hp ρ raw
  have cl : Continuous (Function.uncurry (fun w b => ray x Z w b)) :=
    ((ray x Z).continuous.comp continuous_fst).clm_apply continuous_snd
  have q (ε : ℝ) (ep : 0 < ε) : A.p (fun n => ∃ S, Ripple.Near (tt n) (X n)
      (fun i => U (f n i)) (fun i => V' (f n i)) (W n) S ε) := by
    apply A.more (A.both p.gauge (A.both attrs (near.2 _ ep)))
    rintro n ⟨g,e,S,b⟩
    refine ⟨S,fun w hw j => ?_⟩
    have m := e _ (in_sheet g.raw hw j)
    dsimp only
    rw [m.1,m.2]
    exact b w hw j
  let T (w : Fin 4 → L) (i : Fin 4) := V' (w i) - C.cross (w 0,w 1) * U (w i)
  have good : ∀ᵐ z ∂volume, ¬ ∃ b : ENNReal, 0 < b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ u, b ≤ ρ z (score (ray x Z) T u ε) := by
    rw [ae_iff]
    simp only [not_not]
    exact nonpos_iff_eq_zero.mp (not_lt.mp drop)
  filter_upwards [p.static_checkpoint s Z B be columns ep check C cn cx cy line K hk hp ρ raw,
    p.moving s C cx cy cl soft U V' q ρ raw,good] with z stat move notHit a c ne
  by_cases ec : c = 0
  · simpa [ec] using stat a (ne.resolve_right (not_ne_iff.mpr ec)) 0
  by_contra nz
  apply notHit
  let h := (-c⁻¹) • a
  refine ⟨_,pos_iff_ne_zero.mpr nz,fun ε he => ⟨h,measure_mono_ae ?_⟩⟩
  filter_upwards [ae_all_iff.mpr (move h 0)] with w hw e i
  have value : ray x Z (w 0) h = T w 0 := by
    change ray x Z (w 0) a + T w 0 * c = 0 at e
    rw [show h = (-c⁻¹) • a from rfl,map_smul,smul_eq_mul,eq_neg_of_add_eq_zero_left e]
    field_simp
  have t : ray x Z (w i) h = T w i := hw i value
  simp only [t,sub_self,abs_zero,he.le]

end
end Aperture101.Motion.Nimbus
