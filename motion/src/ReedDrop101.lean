import ReedMotor101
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

def cross (x y:V→K) (p:V) (u v:K) (i:V):K:=u*(y i-y p)-v*(x i-x p)
def drop (R:K):K:=2*R*((4*R+1)*3)
def gain (R:K):K:=2+4*R

theorem minus (a b:K):rad (a-b)≤rad a+rad b:=by
  have t:=rad_add a (-b)
  rw [show a+ -b=a-b by grind,show rad (-b)=rad b by unfold rad;grind] at t
  exact t

theorem product {a b c d:K} (h:rad a≤c) (k:rad b≤d):rad (a*b)≤c*d:=by
  rw [mag_mul]
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right h (mag_nonneg _))
    (OrderedRing.mul_le_mul_of_nonneg_left k (Std.le_trans (mag_nonneg _) h))

theorem diff {a b c d:K} (h:rad a≤c) (k:rad b≤d):rad (a-b)≤c+d:=by
  have m:=minus a b;grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linked (q:Raw s T x y w R) (m:e∈T) (o:Role):
    y (name o e)=(w e).1*x (name o e)+(w e).2:=q.sh _ m _ (Meridian.chosen o e)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_y (q:Raw s T x y w R):
    Lift T x y (fun e=>(w e).1) (fun e=>(w e).2):=fun _ a i=>linked q a i

theorem slope (q:Raw s T x y w R) (v:Height s T x y w) (m:e∈T):rad (w e).1≤2:=by
  have lo:=OrderedRing.mul_le_mul_of_nonneg_left
    (Wave.rad_delta q.gp (by simp:Role.A≠.B) m) (mag_nonneg (w e).1)
  rw [Semiring.mul_one,←mag_mul] at lo
  have h i:=linked q m i
  rw [show (w e).1*(x (name .A e)-x (name .B e))=y (name .A e)-y (name .B e) by
    rw [h,h];grind] at lo
  have w₀ i:rad (y (name i e))≤1:=(rad_box _ _).mpr (v.small _ (Meadow.seen q m i))
  have t:=diff (w₀ .A) (w₀ .B)
  grind

variable {p:V}
theorem crossNear (q:Raw s T x y w R) (v:Height s T x y w)
    (c:compatible T x U V₀ w S) (m:e∈T) (a:Role) (eq:p=name a e)
    (g:∀i:Role,i≠a→Box ε (U (name i e)) ∧ Box ε (V₀ (name i e))) (j:Role):
    rad (cross x y p (U p) (V₀ p) (name j e))≤drop R*ε:=by
  subst p
  let z:=fun p=>V₀ p-(w e).1*U p
  have l:Lift [e] x z (fun q=>(S q).1) (fun q=>(S q).2):=by
    intro f h i
    rw [List.mem_singleton.mp h]
    exact c _ m i
  have w₀(i:Role)(k:i≠a):rad (z (name i e))≤3*ε:=by
    obtain ⟨t,u⟩:=g _ k
    have h:=diff ((rad_box _ _).mpr u) (product (slope q v m) ((rad_box _ _).mpr t))
    unfold z;grind
  obtain ⟨i,k,n,ip,kp⟩:=Wave.other a
  have y₀:=Wave.BigNear (q.restrict (List.singleton_sublist.mpr m)) l List.mem_cons_self n
    (w₀ k kp) (w₀ i ip) a
  have v₀:=(z_link q (lift_y q) m j a).2
  rw [show cross x y (name a e) (U (name a e)) (V₀ (name a e)) (name j e)=
    (x (name a e)-x (name j e))*z (name a e) by
      unfold cross z;rw [linked q m,linked q m];grind]
  rw [drop,Semiring.mul_assoc (2*R),Semiring.mul_assoc (4*R+1)]
  exact product v₀ y₀

end
end Array101.Reed
#print axioms Array101.Reed.crossNear