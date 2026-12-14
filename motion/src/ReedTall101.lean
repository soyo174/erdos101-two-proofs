import ReedDrop101
namespace Array101.Reed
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


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

variable {p:V}
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem crossLift (q:Raw s T x y w R) (p:V) (u v:K):
    Lift T x (cross x y p u v) (fun e=>u*(w e).1-v)
      (fun e=>u*((w e).2-y p)+v*x p):=by
  intro e he i
  unfold cross;rw [linked q he];grind

theorem tall (q:Raw s T x y w R) (v:Height s T x y w)
    (a:∀i∈s,rad (cross x y p u₁ v₁ i)≤c₀):
    rad u₁≤gain R*c₀ ∧ rad v₁≤gain R*c₀:=by
  obtain ⟨e,z,f⟩:=v.rise
  obtain ⟨i,m,l⟩:=v.tall
  have y₀ (j:Role):y (name j e)=0:=by rw [linked q z j,f];dsimp;grind
  have r₀ j:=a _ (Meadow.seen q z j)
  have y₁:=r₀ .A
  have eq (j k):cross x y p u₁ v₁ j-cross x y p u₁ v₁ k=
      u₁*(y j-y k)-v₁*(x j-x k):=by unfold cross;grind
  have e₀:v₁*(x (name .A e)-x (name .B e))=
      cross x y p u₁ v₁ (name .B e)-cross x y p u₁ v₁ (name .A e):=by
    rw [eq,y₀,y₀];grind
  have hz:=diff (r₀ .B) y₁
  rw [←e₀,mag_mul] at hz
  have g:=OrderedRing.mul_le_mul_of_nonneg_left (Wave.rad_delta q.gp (by simp:Role.A≠.B) z)
    (mag_nonneg v₁)
  rw [Semiring.mul_one] at g
  have low:=Std.le_trans g hz
  have d:rad (x (name .A e)-x i)≤R+R:=diff
    ((rad_box _ _).mpr (q.bx _ (Meadow.seen q z .A))) ((rad_box _ _).mpr (q.bx _ m))
  have b:=product low d
  have k:=diff (a _ m) y₁
  have h:=diff k b
  rw [eq,y₀,show u₁*(y i-0)-v₁*(x i-x (name .A e))-v₁*(x (name .A e)-x i)=
    u₁*y i by grind,mag_mul,show rad (y i)=1 by unfold rad;grind,Semiring.mul_one] at h
  rw [show gain R*c₀=c₀+c₀+(c₀+c₀)*(R+R) by unfold gain;grind]
  exact ⟨h,Std.le_trans low (by have :=Std.le_trans (mag_nonneg _) b;grind)⟩

end
end Array101.Reed
#print axioms Array101.Reed.tall