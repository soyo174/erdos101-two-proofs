import ApertureTether101
import QuillLoom101
/- Quadratic feature vectors and a direct coefficient-recovery lemma. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

open Array101.Reed (plus diff linked)
variable {C B₀ E₀ A₀:K} {L₁ L₂ L₃:List K} {z₁ z₂ z₃:V→K}
  {Z:V→Fin (q₀+1+1+1)→K} {σ τ:Quad V→Fin (q₀+1+1+1)→K}

variable {G₀:V→List K} {w₁ w₂ w₃:List K} {A₂:V→Fin q₀→K} {σ₃ τ₃:Quad V→Fin q₀→K}
  {A₃:Quad V→K×K} {B₁ B₂:K}

variable {Ω:(V→K)→Prop} {φ:Nat→K→K} {rate₀:Nat→K}

namespace Panels
open Array101.Harp (Key Scalar)
open Array101.Quill (Quadric)

def faces : Nat→Nat
 | 0=>1
 | n+1=>2+n+faces n

theorem twice_faces (q:Nat):2*faces q=(q+1)*(q+2):=by
  induction q with
  | zero=>rfl
  | succ n h=> rw [faces];grind

def walls : List K→List K
 | []=>[1]
 | x::l=>x::(x*x)::(l.map fun u=>x*u)++walls l

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem walls_length (l:List K):(walls l).length=faces l.length:=by
  induction l with
  | nil=>rfl
  | cons x l h=>simp only [walls,List.length_cons,List.length_append,List.length_map,h,faces];omega

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem mix_more (w l:List K) (b:K) (r:List K):
    mix w ((l.map fun u=>b*u)++r)=b*mix w l+mix (w.drop l.length) r:=by
  induction l generalizing w with
  | nil=>simp only [List.map_nil,List.nil_append,List.length_nil,List.drop_zero,mix];grind
  | cons x l ih=>
    cases w with
    | nil=>simp only [List.drop_nil,mix];grind
    | cons a w=>
      rw [List.map_cons,List.cons_append,mix,mix,ih,List.length_cons,List.drop_succ_cons]
      grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem mix_step (w:List K) (x:K) (l:List K):
    mix w (walls (x::l)) =
    w.headD 0*x + w.tail.headD 0*(x*x) + x*mix w.tail.tail l+mix (w.tail.tail.drop l.length) (walls l):=by
  have pad (w:List K) (x:K) (l:List K):
      mix w (x::l)=w.headD 0*x+mix w.tail l:=by
    cases w <;> simp only [mix,List.headD_cons,List.headD_nil,List.tail_cons,List.tail_nil] <;> grind
  simp only [walls,List.cons_append,pad,mix_more];grind

theorem load_step (w:List K) (n:Nat):load w (n+1)=rad (w.headD 0)+load w.tail n:=by
  cases w <;>simp only [load,List.headD_cons,List.headD_nil,List.tail_cons,List.tail_nil,rad] <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem mix_cold (w:List K) (n:Nat):
    mix w (List.replicate n 0)=0:=by
  induction n generalizing w with
  | zero=>simp [mix]
  | succ n h=>cases w <;>simp only [List.replicate_succ,mix,h] <;>grind

theorem mix_span (w:List K) (n:Nat) (h:∀l:List K,l.length=n→mix w l=0):
    load w n=0:=by
  induction n generalizing w with
  | zero=>simp [load]
  | succ n ih=>
    cases w with
    | nil=>rfl
    | cons a w=>
      have q:=ih w (fun l e=>by have z:=h (0::l) (by simp [e]);rw [mix] at z;grind)
      have y:=h (1::List.replicate n 0) (by simp)
      rw [mix,mix_cold] at y
      rw [load,q,show a=0 by grind]
      unfold rad;grind

theorem load_split (w:List K) (m n:Nat):load w (m+n)=load w m+load (w.drop m) n:=by
  induction m generalizing w with
  | zero=>simp only [Nat.zero_add,load,List.drop_zero];grind
  | succ m h=>
    rw [Nat.succ_add,load_step,load_step w m,h,show w.drop (m+1)=w.tail.drop m by cases w <;>simp]
    grind

theorem walls_span (w:List K) (n:Nat)
    (h:∀l:List K,l.length=n→mix w (walls l)=0):load w (faces n)=0:=by
  induction n generalizing w with
  | zero=>
    have y:=h [] rfl
    cases w with
    | nil=>rfl
    | cons a w=>
      simp only [walls,mix] at y
      rw [faces,load,show load w 0=0 by cases w <;>rfl,show a=0 by grind]
      unfold rad;grind
  | succ n ih=>
    have e (x:K) (l:List K) (a:l.length=n):
        w.headD 0*x + w.tail.headD 0*(x*x) + x*mix w.tail.tail l+
          mix (w.tail.tail.drop n) (walls l)=0:=by
      have y:=h (x::l) (by simp [a])
      rwa [mix_step,a] at y
    have z (l:List K) (a:l.length=n):mix (w.tail.tail.drop n) (walls l)=0:=by
      have:=e 0 l a
      grind
    have r (l:List K) (a:l.length=n):w.headD 0+mix w.tail.tail l=0 ∧ w.tail.headD 0=0:=by
      have y:=e 1 l a
      have y':=e (-1) l a
      rw [z l a] at y y'
      grind
    have c:=r (List.replicate n 0) (by simp)
    rw [mix_cold] at c
    have g:=mix_span w.tail.tail n (fun l m=>by have:=r l m; grind)
    rw [faces,show 2+n+faces n=n+faces n+1+1 by omega,load_step,load_step,load_split,g,ih _ z,c.2,show w.headD 0=0 by grind]
    unfold rad;grind
end Panels
end Slurry
end Ridge
end
end Aperture101.Motion
