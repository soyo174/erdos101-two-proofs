import ApertureFoyerHead101
/- A nonspanning inherited family gains one independently normalized column in the same moving chart. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

open Array101.Ripple (Soft Near)
variable {XX' YY':Nat→V→K} {WW':Nat→Quad V→K×K}
  {U₁ U₂ V₁ V₂ Z₁ Z₂:V→K} {A₀ B₀ C₀ D₀:K} {w₁:Quad V→K×K}

variable {a₁:Fin m→K} {a₂:Fin (m+1)→K}

variable {η η' γ:K} {M' : V→Fin m→K}
open Net (rad_box)
open Beacon (rename renamed)
open Aperture101.Burst.Meter (Gauge)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Y₀:I→K} {W₁ W₀:Quad I→K×K}

open Meridian (tiny tiny_pos tiny_after)
variable {B:K}

open Array101.Wave (Strong link singlemem budget count_sub)
open Array101.Hol (count select_in)
open Array101.Hol.Physical (sides)
open Array101
open CapVal101 (attends)
variable {d₁ b₁:Nat}

variable {zz:Nat→V→K} {aa:Nat→Fin m→K}

structure Jump (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX:Nat→V→K) (MM:Nat→V→Fin m→K) (z:Nat→V→K):Prop where
  near:Faint A ss tt XX z
  size:A.p (fun n=>∀i∈ss n,Box 2 (z n i))
  extra:A.p (fun n=>Excess (ss n) (MM n) (z n))
  clean:Clean A ss (fun n i=>put (z n i) (MM n i))
  soft:∀j,Faint A ss tt XX (fun n i=>put (z n i) (MM n i) j)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Jump.thick (h:Jump A ss tt XX MM zz):Thick A ss tt XX (m+1):=
  ⟨_,h.clean,h.soft⟩

theorem Jump.checkpoint (h:Jump A ss tt XX' MM zz) (p:Pillars A ss tt XX MM C η)
    (d:0<γ) (l:γ≤1) (k:3*γ≤η):
    A.p (fun n=>∀a:Fin (m+1)→K,(∀i∈ss n,
      Box γ (dot (put (zz n i) (MM n i)) a))→∀j,Box 1 (a j)):=
  A.more (A.both h.extra (A.both h.size p.test)) (fun _ v=>v.1.test v.2.1 v.2.2 d l k)

theorem jump (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (no:¬Spans A ss tt XX' MM):
    ∃z,Jump A ss tt XX' MM z:=by
  obtain ⟨z,δ,a,h,d,w⟩:=scout cp no
  obtain ⟨B,j,v⟩:=h.1
  let g:=fun n i=>δ⁻¹*(z n i-dot (MM n i) (a n))
  have y:A.p (fun n=>∀i∈ss n,Box 2 (g n i)):=
    A.more w (fun _ u _ m=>normalize_size d (u.1 _ m))
  have e:A.p (fun n=>Excess (ss n) (MM n) (g n)):=A.more w (fun _ b=>b.2)
  have t:Faint A ss tt XX' g:=by
    apply h.reduce (q.combo (aa:=a) p.exacts (show 0<B+2*δ by grind) ?_) _ y
    apply A.more (A.both v w)
    intro n k i m
    have:=k.1 _ m
    have u:=k.2.1 _ m
    unfold Box at *
    grind only
  refine ⟨g,t,y,e,?_,?_⟩
  · obtain ⟨ε,ep,l,s⟩:=small_fee p.positive
    obtain ⟨γ,dp,u,b⟩:=small_fee ep
    apply independent dp
    apply A.more (A.both e (A.both y p.test))
    intro n h
    exact h.1.test h.2.1 h.2.2 dp (by grind) (by grind)
  intro i
  cases i using Fin.cases with
  | zero=>simpa only [put,Fin.cases_zero] using t
  | succ j=>simpa only [put,Fin.cases_succ] using p.soft q j

end Foyer
end
end Aperture101.Motion
