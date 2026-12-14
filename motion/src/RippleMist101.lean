import ReedElevate101
namespace Array101.Ripple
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
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

variable {U V₀:V→K} {u₁ v₁ β γ η α:K}
open Meridian (tiny tiny_pos tiny_follows)
open Wave (Normed Lift Strong z_link rad_add)

open Hol (yes count_total total_mono total_plus total_flip total_flat total_const count_mono)
open Wave (full link)
variable {A W G:K} {P Q:Nat}

variable {z₂:V→K} {δ₀ ρ κ₀:K} {L₀:List V}

def Soft (t:List (Quad V)) (x z:V→K) (S:Quad V→K×K) (δ:K):Prop:=
  ∀e∈t,∀i:Role,Box δ (z (name i e)-((S e).1*x (name i e)+(S e).2))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Soft.restrict (l:Soft T x z₂ S δ) (d:L.Sublist T):Soft L x z₂ S δ:=
  fun _ h=>l _ (d.subset h)

theorem Soft.widen (l:Soft T x z₂ S δ) (d:δ≤δ₀):Soft T x z₂ S δ₀:=
  fun _ h i=>(l _ h i).widen d

theorem Soft.align (l:Soft T x z₂ S δ):Align T x S (δ+δ):=by
  intro e m f n i j r
  have a:=l e m i
  have b:=l f n j
  rw [←r] at b
  unfold Box at *
  grind

theorem Soft.normal (q:Raw s T x y w R) (l:Soft T x z₂ S δ) (t:e∈T)
    (a:∀p∈s,Box 1 (z₂ p)) (v:δ≤1):rad (S e).1≤4:=by
  have k (i:Role):rad ((S e).1*x (name i e)+(S e).2)≤2:=by
    have r:=a _ (Meadow.seen q t i)
    have u:=l _ t i
    unfold Box at *
    unfold rad;grind
  have z:=diff (k .A) (k .B)
  rw [show (S e).1*x (name .A e)+(S e).2-((S e).1*x (name .B e)+(S e).2)=
      (S e).1*(x (name .A e)-x (name .B e)) by grind,mag_mul] at z
  have h:=OrderedRing.mul_le_mul_of_nonneg_left (Wave.rad_delta q.gp (by simp:Role.A≠.B) t)
    (mag_nonneg (S e).1)
  rw [Semiring.mul_one] at h;grind

theorem Soft.capped (q:Raw s T x y w R) (l:Soft T x z₂ S δ)
    (a:∀p∈s,Box 1 (z₂ p)) (v:δ≤1) (rp:1≤R):Reed.bounded T S (4+4*R):=by
  intro e m
  have r:=l.normal q m a v
  have t:=l e m .A
  have z:=Meadow.seen q m .A
  have g:=a _ z
  have f:=(rad_box _ _).mp (product r ((rad_box _ _).mpr (q.bx _ z)))
  exact ⟨(rad_box _ _).mp (by grind),by unfold Box at *;grind⟩


theorem Soft.breaks (q:Raw s T x y w R) (l:Soft T x z₂ S δ) (m:e∈T)
    (p:Box δ (z₂ (name i e))) (u:¬Box ε (z₂ (name o e)))
    (d:δ≤η) (v:η*(3+2*R)=ε):η≤rad (S e).1:=by
  apply Std.not_lt.mp
  intro n
  have z:=(rad_box _ _).mp (product (Std.le_of_lt n) (z_link q (lift_y q) m i o).2)
  have a:=l e m i
  have b:=l e m o
  apply u;unfold Box at *
  grind

theorem Soft.batch (q:Raw s T x y w R) (l:Soft T x z₂ S δ)
    (t:e∈T) (h:g'∈T)
    (p:Box δ (z₂ (name i e))) (b:Box δ (z₂ (name i g')))
    (m:Box (δ+δ+(δ+δ)) ((S g').1-(S e).1))
    (n:Box (δ+δ+(δ+δ)) ((S g').2-(S e).2))
    (c:η≤rad (S e).1) (a:0<η) (d:δ*(8+4*R)≤η*ε) :
    Box ε (x (name i g')-x (name i e)):=by
  have r:=plus (product ((rad_box _ _).mpr m)
    ((rad_box _ _).mpr (q.bx _ (Meadow.seen q h i)))) ((rad_box _ _).mpr n)
  have y₀:=l e t i
  have y₁:=l g' h i
  have t₀:=diff ((rad_box _ _).mpr p) ((rad_box _ _).mpr y₀)
  have t₁:=diff ((rad_box _ _).mpr b) ((rad_box _ _).mpr y₁)
  have z:=diff (diff t₁ t₀) r
  rw [show (z₂ (name i g')-(z₂ (name i g')-((S g').1*x (name i g')+(S g').2)))-
      (z₂ (name i e)-(z₂ (name i e)-((S e).1*x (name i e)+(S e).2)))-
      (((S g').1-(S e).1)*x (name i g')+((S g').2-(S e).2))=
      (S e).1*(x (name i g')-x (name i e)) by grind,mag_mul] at z
  have w₀:=OrderedRing.mul_le_mul_of_nonneg_right c (mag_nonneg (x (name i g')-x (name i e)))
  rw [←rad_box]
  exact Std.not_lt.mp (fun g=>Std.not_lt.mpr (show η*rad (x (name i g')-x (name i e))≤η*ε by grind)
    (OrderedRing.mul_lt_mul_of_pos_left g a))

end
end Array101.Ripple
#print axioms Array101.Ripple.Soft.batch