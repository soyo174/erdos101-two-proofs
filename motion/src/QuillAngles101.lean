import QuillSeed101
import AperturePulley101
namespace Array101.Quill
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}

open Array101.Reed

open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {S:Quad V→K×K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

open Variation (tot tc tn nn mono same single parseval bessel rms)
variable {p:V} {F:List V} {v₁' v₂:V→K} {Ψ:(V→K)→Prop} {C:K}

  {W₀:List (V→K)} {z₃ v₁:V→K}
open CapVal101 (attends)
open Meridian (role_distinct)
open Wave (singlemem)
open Ripple (tot_cut Space Pack widenSpace amplify)


open Array101.Swift
section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def slope (x y a b:K):K:=(a-b)*(x-y)⁻¹

theorem hit (x y a b:K) (ne:x≠y):slope x y a b*(x-y)=a-b:=by
  have z:x-y≠0:=by grind
  have:=Field.mul_inv_cancel z
  unfold slope;grind

theorem exact_hit (x y a b c:K) (ne:x≠y) (w:c*(x-y)=a-b):slope x y a b=c:=by
  have z:=hit x y a b ne
  grind

def Log (D:Pen K) (x y:K):K:=slope x y (D x) (D y)

theorem quotient (D:Pen K) (x y z:K) (a:x≠z) (b:y≠z):
    let g:=(x-z)*(y-z)⁻¹
    g≠0 ∧ D g=(Log D x z-Log D y z)*g:=by
  let g:=(x-z)*(y-z)⁻¹
  have eq:g*(y-z)=x-z:=by
    have:=Field.mul_inv_cancel (show y-z≠0 by grind)
    unfold g;grind
  have h:=congrArg D.fn eq
  rw [D.mul,D.sub,D.sub] at h
  have x₀:Log D x z*(x-z)=D x-D z:=hit _ _ _ _ a
  have y₀:Log D y z*(y-z)=D y-D z:=hit _ _ _ _ b
  change g≠0 ∧ D g=(Log D x z-Log D y z)*g
  constructor
  · grind
  have : D g*(y-z)=(Log D x z-Log D y z)*g*(y-z):=by grind
  grind

def turn (x y z w a b c d:K):K:=
  slope x w a d-slope y w b d+slope y z b c-slope x z a c

variable {X:Role→K}
def diverse (X:Role→K):Prop:=∀i j:Role,i≠j→X i≠X j

theorem still (D:Pen K) (ne:diverse X):
    D (Pendulum.cross X)=0 ↔
    turn (X .A) (X .B) (X .C) (X .D) (D (X .A)) (D (X .B)) (D (X .C)) (D (X .D))=0:=by
  obtain ⟨p,b⟩:=quotient D (X .A) (X .B) (X .D) (ne _ _ (by simp)) (ne _ _ (by simp))
  obtain ⟨a,c⟩:=quotient D (X .B) (X .A) (X .C) (ne _ _ (by simp)) (ne _ _ (by simp))
  unfold Pendulum.cross Pendulum.ratio
  rw [D.mul,b,c]
  unfold Log at b c ⊢
  unfold turn
  constructor <;> intro h <;> grind

end
end
end Array101.Quill
#print axioms Array101.Quill.still