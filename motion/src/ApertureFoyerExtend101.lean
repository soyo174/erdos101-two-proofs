import ApertureFoyerReplace101
/- Extend any fixed asymptotically independent family by one whenever there are more independent soft columns. The old columns need not belong to the other family. -/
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

variable {NN:Nat→V→Fin k→K} {ZZ:Nat→V→Fin m→K} {dd:Nat→K}
open Burst.Meter (trio facade leadIn leadIn_eta facade_dot Checkpoint ballotBox tailBox)

theorem extend_one (h:Clean A ss MM) (f:Thick A ss tt XX k) (b:m<k):
    ∃z:Nat→V→K,Faint A ss tt XX z ∧
      Clean A ss (fun n i=>put (z n i) (MM n i)):=by
  apply Classical.byContradiction
  intro no
  have y:¬Frame A ss tt XX MM:=fun g=>Nat.not_le.mpr b (g.bounds f)
  apply y
  intro z p
  let L:=fun n i=>put (z n i) (MM n i)
  have n:¬Clean A ss L:=fun u=>no ⟨z,p,u⟩
  obtain ⟨a,m⟩:=Classical.not_forall.mp n
  have u:Vanishes A ss (fun n i=>dot (L n i) a):=
    Classical.byContradiction (fun g=>m (fun e=>(g e).elim))
  have w:=h.tail (rr:=z) u (fun r=>m (fun _=>r))
  refine ⟨fun j=> -(a 0)⁻¹*a j.succ,?_⟩
  intro δ dp
  obtain ⟨ε,ep,d⟩:=scale_down (show 0<rad ((a 0)⁻¹)+1 by have:=Burst.mag_nonneg ((a 0)⁻¹);grind) dp
  apply A.more (u _ ep)
  intro n g i p
  have l:=g i p
  dsimp only [L] at l ⊢
  rw [dot_put] at l
  have c:Box (rad ((a 0)⁻¹)+1) ((a 0)⁻¹):=by rw [←Net.rad_box];grind
  have e:=l.prod c
  rw [d] at e
  rw [(dot_linear (MM n i)).scale (fun j=>a j.succ) _]
  have:=Field.mul_inv_cancel w
  have k:z n i- -(a 0)⁻¹*dot (MM n i) (fun j=>a j.succ)=
      (z n i*a 0+dot (MM n i) (fun j=>a j.succ))*(a 0)⁻¹:=by grind only
  rw [k]
  exact e


theorem rotation (h:Clean A ss (fun n i=>put (zz n i) (facade (XX n) (YY n) (MM n) i))):
    Clean A ss (fun n i=>facade (XX n) (YY n) (fun i=>put (zz n i) (MM n i)) i):=by
  intro a
  obtain ⟨p,r,rfl⟩:=leadIn_eta a
  obtain ⟨q,r,rfl⟩:=leadIn_eta r
  obtain ⟨u,r,rfl⟩:=leadIn_eta r
  obtain ⟨v,r,rfl⟩:=leadIn_eta r
  intro b
  have y:∀j,leadIn v (trio p q u r) j=0:=by
    apply h
    intro ε ep
    apply A.more (b ε ep)
    intro n e i k
    have w:=e i k
    dsimp only at w ⊢
    change Box ε (dot (leadIn _ _) _) 
    rw [Burst.Meter.leadIn_dot,facade_dot]
    change Box ε (dot (facade _ _ _ _) (trio p q u (leadIn v r))) at w
    rw [facade_dot] at w
    change Box ε (_ + dot (leadIn _ _) (leadIn v r)) at w
    rw [Burst.Meter.leadIn_dot] at w
    unfold Box at w ⊢
    grind only
  simp only [trio,leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ] at y ⊢
  grind only


theorem expand_facade (h:Clean A ss (fun n i=>facade (XX n) (YY n) (fun _ (_:Fin 0)=>(0:K)) i))
    (f:Thick A ss tt XX k) (b:m+3≤k):
    ∃Z:Nat→V→Fin m→K,(∀j,Faint A ss tt XX (fun n i=>Z n i j)) ∧
      Clean A ss (fun n=>facade (XX n) (YY n) (Z n)):=by
  induction m with
  | zero =>
    refine ⟨fun _ _ _=>0,fun j=>Fin.elim0 j,h⟩
  | succ m ih =>
    obtain ⟨Z,p,q⟩:=ih (by omega)
    obtain ⟨z,r,u⟩:=extend_one q f (by omega)
    refine ⟨fun n i=>put (z n i) (Z n i),?_,rotation u⟩
    intro j
    cases j using Fin.cases with
    | zero=>simpa only [put,Fin.cases_zero] using r
    | succ j=>simpa only [put,Fin.cases_succ] using p j

end Foyer
end
end Aperture101.Motion
