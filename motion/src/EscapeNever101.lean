import EscapeStaticMark101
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

theorem Panel.never (p : Panel A ss tt f X Y W x y R d D)
    (s : Season A ss tt f)
    (h : Mom101.Escape.Jet.Chart x l P) (U V' : C(L,ℝ))
    (wave : ℕ → Mode V ℝ)
    (attrs : A.p (fun n => ∀ i ∈ ss n, U (f n i) = (wave n).u i ∧ V' (f n i) = (wave n).v i))
    (remote : Remote A ss tt X Y wave)
    (soft : ∀ a, Foyer.Faint A ss tt X (fun n i => l (f n i) a))
    (C : Cloud L) (cx : C.x = x) (cy : C.y = y)
    (line : ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)), Pack.orient C w)
    (K : ℝ) (hk : C.K ≤ K)
    (hp : ∀ i j : Fin 4, i ≠ j →
      let η := (s.γ : Measure (Fin 4 → L)).map (two i j)
      η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
      η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume)
    (ρ : Kernel Rect101.Shift.Pt (Fin 4 → L)) [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (s.γ : Measure (Fin 4 → L)).map (fun w => (Pack.pos C w,w))) :
    ¬ recurrent l (fun w i => V' (w i) - C.cross (w 0,w 1) * U (w i)) ρ := by
  intro recurs
  have cl : Continuous (Function.uncurry (fun w b => l w b)) :=
    (l.continuous.comp continuous_fst).clm_apply continuous_snd
  have mt (i : Fin 4) : Measurable (fun w : Fin 4 → L =>
      V' (w i) - C.cross (w 0,w 1) * U (w i)) :=
    (V'.continuous.measurable.comp (measurable_pi_apply _)).sub
      ((C.mc.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
        (U.continuous.measurable.comp (measurable_pi_apply _)))
  obtain ⟨G,mg,eq⟩ := recover_law l mt (Pack.pos_ms C) raw recurs
  have sh : Mom101.Escape.Jet.Chart C.x l P := cx.symm ▸ h
  have sa : ∀ᵐ w ∂(s.γ : Measure (Fin 4 → L)),
      ∀ b : E, ∃ j k : ℝ, ∀ i, l (w i) b = j + C.x (w i) * k := by
    rw [cx]
    exact p.affine_all s cl soft
  obtain ⟨a,b,r,u,v,c,i,hit⟩ := sh.part (s.γ : Measure (Fin 4 → L))
    line K hk hp (suitable line K hk hp) U V' G mg eq sa (p.synchronized s C cx cy cl soft)
  rw [cx,cy] at hit
  obtain ⟨B,pb,e⟩ := p.contact s U.continuous V'.continuous
    (show Continuous (fun z => l z a + u*y z + x z*(l z r + c*y z)) by fun_prop)
    (show Continuous (fun z => l z b + v*y z + y z*(l z r + c*y z)) by fun_prop) hit
  have join (q : E) (w : ℝ) :
      Foyer.Faint A ss tt X (fun n i => l (f n i) q + w * Y n i) := by
    have e := Burst.Meter.faint_join p.height_soft (soft q) w
    simpa only [mul_comm w,add_comm] using e
  apply remote _ _ _ (join a u) (join b v) (join r c)
  refine ⟨side i,B,pb,fun ε ep => ?_⟩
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
