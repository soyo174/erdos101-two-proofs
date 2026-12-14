import ReedArm101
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

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

def scale (M:Motor K) (R:K):K:=R+rad M.p+rad M.q+rad M.a+rad M.b+
    rad M.c+rad M.d+rad M.i+rad M.j
def bulk (A:K):K:=A+A*A+A*A+(A*A+A*A)*A
def brim (M:Motor K) (R:K):K:=1+bulk (scale M R)

theorem motorBound (M:Motor K) (rp:1≤R) (h:Box R u₁) (k:Box 1 v₁):
    rad (M.X u₁ v₁)≤bulk (scale M R) ∧ rad (M.Y u₁ v₁)≤bulk (scale M R):=by
  have :=mag_nonneg M.p
  have :=mag_nonneg M.q
  have :=mag_nonneg M.a
  have :=mag_nonneg M.b
  have :=mag_nonneg M.c
  have :=mag_nonneg M.d
  have :=mag_nonneg M.i
  have :=mag_nonneg M.j
  have b {c:K} (m:c∈M.script8):rad c≤scale M R:=by
    simp only [Motor.script8,List.mem_cons,List.mem_nil_iff] at m
    unfold scale;grind
  have x₀:rad u₁≤scale M R:=by rw [rad_box];apply h.widen;unfold scale;grind
  have y₀:rad v₁≤scale M R:=by rw [rad_box];apply k.widen;unfold scale;grind
  have fg:=plus (product (b (c:=M.i) (by simp [Motor.script8])) x₀)
    (product (b (c:=M.j) (by simp [Motor.script8])) y₀)
  exact ⟨plus (plus (plus (b (c:=M.p) (by simp [Motor.script8]))
      (product (b (c:=M.a) (by simp [Motor.script8])) x₀))
      (product (b (c:=M.b) (by simp [Motor.script8])) y₀)) (product fg x₀),
    plus (plus (plus (b (c:=M.q) (by simp [Motor.script8]))
      (product (b (c:=M.c) (by simp [Motor.script8])) x₀))
      (product (b (c:=M.d) (by simp [Motor.script8])) y₀)) (product fg y₀)⟩

theorem brim_pos (M:Motor K) (p:1≤R): 1≤brim M R:=by
  have :=mag_nonneg M.p
  have :=mag_nonneg M.q
  have :=mag_nonneg M.a
  have :=mag_nonneg M.b
  have :=mag_nonneg M.c
  have :=mag_nonneg M.d
  have :=mag_nonneg M.i
  have :=mag_nonneg M.j
  have a:0≤scale M R:=by unfold scale;grind
  have t:=OrderedRing.mul_nonneg a a
  have :=OrderedRing.mul_nonneg (show 0≤scale M R*scale M R+scale M R*scale M R by grind) a
  unfold brim bulk;grind

def room (R A:K):K:=1+2*R+3*A+6*A*(R+1)

theorem arm {A:K} (q:Raw s T x y w R) (h:Height s T x y w)
    (c:compatible T x U V₀ w S) (p:1≤R) (a:1≤A) (b:∀i∈s,low U V₀ A i):
    Arm s T x y U V₀ w S (room R A):=by
  have :=OrderedRing.mul_nonneg (show 0≤A by grind) (show 0≤R by grind)
  have r:R≤room R A:=by unfold room;grind
  have v:A≤room R A:=by unfold room;grind
  refine ⟨⟨q.gr,q.th,q.sh,q.gp,fun i m=>(q.bx _ m).widen r⟩,h,c,?_,?_,
    fun i m=>(b _ m).1.widen v⟩
  · intro e m
    have k:=slope q h m
    have z:=Meadow.seen q m .A
    have u:=diff ((rad_box _ _).mpr (h.small _ z)) (product k ((rad_box _ _).mpr (q.bx _ z)))
    rw [linked q m,show (w e).1*x (name .A e)+(w e).2-(w e).1*x (name .A e)=(w e).2 by grind] at u
    constructor <;> rw [←rad_box,room] <;> grind
  intro e m
  have z (i:Role):rad ((S e).1*x (name i e)+(S e).2)≤3*A:=by
    rw [←c _ m]
    obtain ⟨j,g⟩:=b _ (Meadow.seen q m i)
    have :=diff ((rad_box _ _).mpr g) (product (slope q h m) ((rad_box _ _).mpr j))
    grind
  have k:=diff (z .A) (z .B)
  rw [show (S e).1*x (name .A e)+(S e).2-((S e).1*x (name .B e)+(S e).2)=
      (S e).1*(x (name .A e)-x (name .B e)) by grind,mag_mul] at k
  have l:=OrderedRing.mul_le_mul_of_nonneg_left (Wave.rad_delta q.gp (by simp:Role.A≠.B) m)
    (mag_nonneg (S e).1)
  rw [Semiring.mul_one] at l
  have u:=diff (z .A) (product (Std.le_trans l k)
    ((rad_box _ _).mpr (q.bx _ (Meadow.seen q m .A))))
  rw [show (S e).1*x (name .A e)+(S e).2-(S e).1*x (name .A e)=(S e).2 by grind] at u
  constructor <;> rw [←rad_box,room] <;> grind

end
end Array101.Reed
#print axioms Array101.Reed.arm