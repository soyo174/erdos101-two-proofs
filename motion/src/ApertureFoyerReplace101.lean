import ApertureFoyerQuota101
import PaletteNormals101
/- Any representation modulo vanishing errors can be summed with fixed coefficients. No uniform bound on the representing matrix is needed. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_front (p:Fin (m+1)→K) (v:Fin (m+1)→K):
    dot p v=p 0*v 0+dot (fun i=>p i.succ) (fun j=>v j.succ):=by
  unfold dot Variation.tot
  rw [List.finRange_succ]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]

theorem replace_total (L:Fin m→Fin k→K)
    (q:∀j,Vanishes A ss (fun n i=>MM n i j-dot (NN n i) (L j))) (a:Fin m→K):
    Vanishes A ss (fun n i=>dot (MM n i) a-
      dot (NN n i) (fun j=>dot (fun b=>L b j) a)):=by
  induction m with
  | zero =>
    intro ε ep
    apply A.all
    intro n i _
    have z (p v:Fin 0→K):dot p v=0:=by simp [dot,Variation.tot]
    dsimp only
    simp only [z,(dot_linear _).zero]
    unfold Box
    grind only
  | succ m ih =>
    intro ε ep
    obtain ⟨δ,dp,_,p⟩:=small_fee ep
    obtain ⟨θ,tp,eq⟩:=scale_down (show 0<rad (a 0)+1 by have:=Burst.mag_nonneg (a 0);grind) dp
    have b:=ih (MM:=fun n i j=>MM n i j.succ) (fun j=>L j.succ)
      (fun j=>q j.succ) (fun j=>a j.succ) δ dp
    apply A.more (A.both (q 0 θ tp) b)
    rintro n ⟨h,w⟩ i v
    have d:= (h i v).prod (show Box (rad (a 0)+1) (a 0) by rw [←rad_box];grind)
    have y:=w i v
    have e:(fun j=>dot (fun b=>L b j) a) =
        fun j=>dot (fun b:Fin m=>L b.succ j) (fun b=>a b.succ)+a 0*L 0 j:=by
      funext j
      rw [dot_front (fun b=>L b j)]
      grind only
    dsimp only
    rw [dot_front (MM n i),e,dot_linear (NN n i) (fun j=>
      dot (fun b:Fin m=>L b.succ j) (fun b=>a b.succ)) (L 0) (a 0)]
    unfold Box at y d ⊢
    grind only

theorem Frame.bounds (h:Frame A ss tt XX NN) (g:Thick A ss tt XX m):m≤k:=by
  obtain ⟨MM,d,f⟩:=g
  have map0 (j:Fin m):∃a:Fin k→K,Vanishes A ss
      (fun n i=>MM n i j-dot (NN n i) a):=h _ (f j)
  obtain ⟨L,w⟩:=Classical.axiomOfChoice map0
  have q:Space (fun _ :Fin k→K=>True):=⟨fun _ _=>trivial,fun _ _ _=>trivial⟩
  have z:Enough (List.finRange k) (fun _ :Fin k→K=>True) m:=by
    apply Enough.family (M:=fun i j=>L j i) q trivial (fun _=>trivial)
    intro a p
    apply d
    have e:(fun i=>dot (fun j=>L j i) a)=fun _=>0:=
      funext (fun i=>p i (List.mem_finRange _))
    have u:=replace_total L w a
    intro ε ep
    apply A.more (u ε ep)
    intro n b i l
    have r:=b i l
    dsimp only at r
    rw [e,(dot_linear _).zero,show ∀x:K,x-0=x by intro x;grind] at r
    exact r
  simpa only [List.length_finRange] using z (List.finRange k) (fun _ _ r=>r)

end Foyer
end
end Aperture101.Motion
