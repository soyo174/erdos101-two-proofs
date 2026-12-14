import PaletteCaps101
import EscapeLight101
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
omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] [CompactSpace L]

theorem Panel.static_fest (p:Panel A ss tt f X Y W x y R d D)
    (be:A.p (fun n=>∀i∈ss n,∀j,Z j (f n i)=B n i j))
    (hit:Concentrates A ss tt X W (fun n _=>B n)) :
    ∃γ:ℝ,0<γ ∧ Nonempty (Caps m γ False) ∧ Fest A ss tt f X W
      (flare (σ:=False) (δ:=γ) x 0 0 Z) := by
  obtain ⟨b,hb,δ,hδ,r⟩:=hit
  refine ⟨min δ 1,lt_min hδ one_pos,Caps.inhabited (min_le_right _ _) _,b,hb,?_⟩
  intro ε ep k u kp up
  apply A.more (A.both (A.both p.gauge p.labels) (A.both be (r _ ep _ _ kp up)))
  rintro n ⟨⟨g,read⟩,cols,cards,q,w⟩
  refine ⟨cards,q,?_⟩
  intro c hc
  obtain ⟨a,b,v,ha,hb,hv,⟨j,l⟩,ok⟩:=w _ hc
  have mem:=shells_admit ha hb (c:=0) (δ:=min δ 1) (by norm_num [Box]) hv
    (Or.inr ⟨j,(min_le_left _ _).trans l.le⟩) (Or.inr rfl : False ∨ (0:ℝ)=0)
  refine ⟨⟨_,mem⟩,?_⟩
  intro e he
  have i:e.a∈ss n:=in_sheet g.raw ((q.bounds hc).1 he) .A
  have eq:(fun j=>Z j (f n e.a))=B n e.a:=funext (cols e.a i)
  rw [flare_value, eq, (read _ i).1,mul_zero,zero_add]
  exact abs_le.mpr (ok e he e.a (.inl rfl))

theorem Panel.moving_fest (p:Panel A ss tt f X Y W x y R d D)
    (be:A.p (fun n=>∀i∈ss n,∀j,Z j (f n i)=B n i j))
    (attrs:A.p (fun n=>∀i∈ss n,U (f n i)=(wave n).u i ∧ V' (f n i)=(wave n).v i))
    (hit:Concentrates A ss tt X W (combined W B wave)) :
    ∃γ:ℝ,0<γ ∧ Nonempty (Caps m γ True) ∧ Fest A ss tt f X W
      (flare (σ:=True) (δ:=γ) x U V' Z) := by
  obtain ⟨b,hb,δ,hδ,r⟩:=hit
  refine ⟨min δ 1,lt_min hδ one_pos,Caps.inhabited (min_le_right _ _) _,b,hb,?_⟩
  intro ε ep k u kp up
  apply A.more (A.both (A.both p.gauge p.labels) (A.both be (A.both attrs (r _ ep _ _ kp up))))
  rintro n ⟨⟨g,read⟩,cols,data,cards,q,w⟩
  refine ⟨cards,q,?_⟩
  intro c hc
  obtain ⟨a,b,v,ha,hb,hv,⟨j,l⟩,ok⟩:=w _ hc
  obtain ⟨t,v,rfl⟩:=leadIn_eta v
  have hull:min δ 1≤Net.rad t ∨ ∃j,min δ 1≤Net.rad (v j):=by
    cases j using Fin.cases with
    | zero => exact Or.inl ((min_le_left _ _).trans l.le)
    | succ j => exact Or.inr ⟨j,(min_le_left _ _).trans l.le⟩
  have mem:=shells_admit ha hb (v:=v) (c:=t) (hv 0) (fun j=>hv j.succ) hull
    (Or.inl trivial : True ∨ t=0)
  refine ⟨⟨_,mem⟩,?_⟩
  intro e he
  have i:e.a∈ss n:=in_sheet g.raw ((q.bounds hc).1 he) .A
  have eq:(fun j=>Z j (f n e.a))=B n e.a:=funext (cols e.a i)
  have fit:=ok e he e.a (.inl rfl)
  rw [combined,anchored,leadIn_dot] at fit
  rw [flare_value,eq,(read _ i).1,(data _ i).1,(data _ i).2]
  exact abs_le.mpr fit
end
end Aperture101.Motion.Nimbus

#print axioms Aperture101.Motion.Nimbus.Panel.static_fest
#print axioms Aperture101.Motion.Nimbus.Panel.moving_fest