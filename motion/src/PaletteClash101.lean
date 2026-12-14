import PaletteFit101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
open ProbabilityTheory Mom101.Escape.Jet Rect101
open Burst.Meter (Band Gauge Concentrates facade leadIn spoke combined Oblique Checkpoint
  anchored Dispersion Remote)
open Ridge.Compression (Mode)
open Array101.Wave (Strong)
noncomputable section
set_option maxHeartbeats 1000000
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {x y : C(L,ℝ)} {d m : ℕ}
  [CompactSpace L] {U V' : C(L,ℝ)} {Z : Fin m → C(L,ℝ)}
  {B : ℕ → V → Fin m → ℝ} {wave : ℕ → Mode V ℝ}


open Burst.Meter (leadIn_eta leadIn_dot)

/-- The parameter is chosen after disintegration. No countable union
over hyperplanes is used. -/
theorem Panel.static_clash (hi:Impulse V) (p:Panel A ss tt f X Y W x y R d D)
    (be:A.p (fun n=>∀i∈ss n,∀j,Z j (f n i)=B n i j))
    (cols:∀j,Foyer.Faint A ss tt X (fun n i=>B n i j)) {η:ℝ} (ep:0<η)
    (check:A.p (fun n=>Checkpoint (ss n) (facade (X n) (Y n) (B n)) η)) :
    ¬Concentrates A ss tt X W (fun n _=>B n) := by
  intro hit
  obtain ⟨δ,dp,inh,fest⟩:=p.static_fest be hit
  obtain ⟨s,C,cn,cx,cy,line,K,hk,hp⟩:=p.cloud
  have ch:=suitable line K hk hp
  obtain ⟨ρ,fin,raw⟩:=Pack.construct (zero_lt_one.trans_le (C.big.trans hk)) (hp 0 1 (by decide)).2
  have pos:=hi p s C cn cx cy ch _ (flare_cont _ _ _ _) fest ρ raw
  have no:=p.static_checkpoint s Z B be cols ep check C cn cx cy line K hk hp ρ raw
  refine pos.ne' (measure_mono_null ?_ (ae_iff.mp no))
  rintro z ⟨q,fits⟩ h
  have eq:q.val.2=0:=q.property.2.2.resolve_left id
  have ne:= (q.live dp).resolve_right (not_ne_iff.mpr eq)
  simp only [flare,eq,mul_zero,add_zero] at fits
  exact fits.ne' (h _ ne 0)

/-- A second fibre exclusion covers the extra moving column.
The angular budget used in the two cases is identical. -/
theorem Panel.moving_clash (hi:Impulse V) (p:Panel A ss tt f X Y W x y R d D)
    (be:A.p (fun n=>∀i∈ss n,∀j,Z j (f n i)=B n i j))
    (cols:∀j,Foyer.Faint A ss tt X (fun n i=>B n i j)) {η:ℝ} (ep:0<η)
    (check:A.p (fun n=>Checkpoint (ss n) (facade (X n) (Y n) (B n)) η))
    (attrs:A.p (fun n=>∀i∈ss n,U (f n i)=(wave n).u i ∧ V' (f n i)=(wave n).v i))
    (near:Foyer.Flicker A ss tt X W wave) (remote:Remote A ss tt X Y wave) :
    ¬Concentrates A ss tt X W (combined W B wave) := by
  intro hit
  obtain ⟨δ,dp,inh,fest⟩:=p.moving_fest be attrs hit
  obtain ⟨s,C,cn,cx,cy,line,K,hk,hp⟩:=p.cloud
  have ch:=suitable line K hk hp
  obtain ⟨ρ,fin,raw⟩:=Pack.construct (zero_lt_one.trans_le (C.big.trans hk)) (hp 0 1 (by decide)).2
  have pos:=hi p s C cn cx cy ch _ (flare_cont _ _ _ _) fest ρ raw
  have no:=p.light s U V' wave attrs near remote Z B be cols ep check C cn cx cy line K hk hp ρ raw
  refine pos.ne' (measure_mono_null ?_ (ae_iff.mp no))
  rintro z ⟨q,fits⟩ h
  exact fits.ne' (h _ _ (q.live dp))
end
end Aperture101.Motion.Nimbus

#print axioms Aperture101.Motion.Nimbus.Panel.static_clash
#print axioms Aperture101.Motion.Nimbus.Panel.moving_clash