import ApertureFoyerFind101
/- Rebase a single finite panel onto its three natural coordinates without losing conditioning. -/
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

variable {XX₀ YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}

variable {GG:Nat→V→Fin m→K}

theorem finite_subset (V:Type) (R:K) (m k:Nat) (η β:K) (ep:0<η) (bp:0<β)
    (l:m+3≤k):
    ∃η':K,0<η' ∧ ∀{s:List V}{t:List (Quad V)}{x y:V→K}{Z:Quad V→K×K}
      {d:K}{Y:V→K}{W:Quad V→K×K}{M:V→Fin k→K},
      Gauge s t x y Z R d Y W→(∀i∈s,∀j,Box β (M i j))→Checkpoint s M η→
      ∃g:Fin m→Fin k,Checkpoint s (facade x Y (fun i j=>M i (g j))) η':=by
  induction m with
  | zero =>
    have h:=Burst.mag_nonneg (3*(2*R+1))
    obtain ⟨θ,tp,te⟩:=scale_down (show 0<rad (3*(2*R+1))+1 by grind) (show (0:K)<1 by grind)
    have g:ballotBox R θ≤1:=by
      have z:=OrderedRing.mul_le_mul_of_nonneg_right
        (show 3*(2*R+1)≤rad (3*(2*R+1))+1 by unfold rad;grind) (Std.le_of_lt tp)
      unfold ballotBox tailBox
      grind only
    refine ⟨θ,tp,?_⟩
    intro s t x y Z d Y W M gauge _ _
    refine ⟨Fin.elim0,?_⟩
    intro a
    obtain ⟨u,r,rfl⟩:=leadIn_eta a
    obtain ⟨v,r,rfl⟩:=leadIn_eta r
    obtain ⟨w,r,rfl⟩:=leadIn_eta r
    intro b
    have p:∀i∈s,Box θ (u+v*x i+w*Y i):=by
      intro i z
      have o:=b i z
      change Box θ (dot (facade _ _ _ _) (trio u v w r)) at o
      rw [facade_dot] at o
      have h₀ (f:Fin 0→K):dot f r=0:=by simp [dot,Variation.tot]
      rw [h₀] at o
      unfold Box at o ⊢
      grind only
    have q:=gauge.basic u v w θ p
    simp only [leadIn,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
    exact ⟨q.1.widen g,q.2.1.widen g,q.2.2.widen g,fun j=>Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨θ,tp,base⟩:=ih (by omega)
    obtain ⟨δ,dp,sep⟩:=find_gap V k ep
    obtain ⟨γ,p,chg⟩:=gap_check (V:=V) (m:=m+3) dp tp (show 0≤β by grind)
    refine ⟨γ,p,?_⟩
    intro s t x y Z d Y W M gauge b h
    obtain ⟨g,r⟩:=base gauge b h
    obtain ⟨j,J⟩:=sep (N:=facade x Y (fun i l=>M i (g l))) (by omega) h
    have h₁:=chg (Z:=fun i=>M i j) r (fun i u=>b i u j) J
    have h₂:=rotate_check h₁
    refine ⟨Fin.cases j g,?_⟩
    have e:(fun i l=>M i (Fin.cases j g l))=fun i=>put (M i j) (fun l=>M i (g l)):=by
      funext i l
      cases l using Fin.cases <;>simp [put]
    rw [e]
    exact h₂

theorem finite_rebase (V:Type) (R:K) (m:Nat) (η β:K) (ep:0<η) (bp:0<β):
    ∃η':K,0<η' ∧ ∀{s:List V}{t:List (Quad V)}{x y:V→K}{Z:Quad V→K×K}
      {d:K}{Y:V→K}{W:Quad V→K×K}{M:V→Fin (m+3)→K},
      Gauge s t x y Z R d Y W→(∀i∈s,∀j,Box β (M i j))→Checkpoint s M η→
      ∃g:Fin m→Fin (m+3),Checkpoint s (facade x Y (fun i j=>M i (g j))) η':=
  finite_subset V R m (m+3) η β ep bp (Std.le_refl _)

end Foyer
end
end Aperture101.Motion
