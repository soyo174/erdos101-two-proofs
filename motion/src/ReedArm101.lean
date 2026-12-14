import ReedNormalize101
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

def low (U V₀:V→K) (ε:K) (i:V):Prop:=Box ε (U i) ∧ Box ε (V₀ i)

theorem low_widen (h:ε≤δ) (i:V) (a:low U V₀ ε i):low U V₀ δ i:=
  ⟨a.1.widen h,a.2.widen h⟩

structure Arm (s:List V) (T:List (Quad V)) (x y U V₀:V→K) (w S:Quad V→K×K) (R:K):Prop where
  raw:Raw s T x y w R
  ori:Height s T x y w
  pass:compatible T x U V₀ w S
  cap:bounded T w R
  vel:bounded T S R
  upper:∀p∈s,Box R (U p)

theorem Arm.off (l:Arm s T x y U V₀ w S R) (m:e∈T) (b:low U V₀ ε (name i e)):
    rad ((S e).1*x (name i e)+(S e).2)≤3*ε:=by
  rw [←l.pass _ m]
  have h:=diff ((rad_box _ _).mpr b.2) (product (slope l.raw l.ori m) ((rad_box _ _).mpr b.1))
  grind

theorem plus {a b c d:K} (h:rad a≤c) (k:rad b≤d):rad (a+b)≤c+d:=by
  have m:=rad_add a b;grind

theorem Arm.sweep (l:Arm s T x y U V₀ w S R) (t:e∈T) (h:g'∈T)
    (p:low U V₀ δ (name i e)) (q:low U V₀ δ (name i g'))
    (m:Box δ ((S g').1-(S e).1)) (n:Box δ ((S g').2-(S e).2))
    (c:η≤rad (S e).1) (a:0<η) (d:δ*(7+R)=η*ε) :
    Box ε (x (name i g')-x (name i e)):=by
  have r:=plus (product ((rad_box _ _).mpr m)
    ((rad_box _ _).mpr (l.raw.bx _ (Meadow.seen l.raw h i)))) ((rad_box _ _).mpr n)
  have z:=diff (diff (l.off h q) (l.off t p)) r
  rw [show (S g').1*x (name i g')+(S g').2-((S e).1*x (name i e)+(S e).2)-
      (((S g').1-(S e).1)*x (name i g')+((S g').2-(S e).2))=
      (S e).1*(x (name i g')-x (name i e)) by grind,mag_mul,
      show 3*δ+3*δ+(δ*R+δ)=η*ε by rw [←d];grind] at z
  have w₀:=OrderedRing.mul_le_mul_of_nonneg_right c (mag_nonneg (x (name i g')-x (name i e)))
  rw [←rad_box]
  exact Std.not_lt.mp (fun g=>Std.not_lt.mpr (Std.le_trans w₀ z)
    (OrderedRing.mul_lt_mul_of_pos_left g a))

end
end Array101.Reed
#print axioms Array101.Reed.Arm.sweep