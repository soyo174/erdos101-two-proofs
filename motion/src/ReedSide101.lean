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

variable {p:V}
open Meridian (role_distinct)
open CapVal101 (attends)

theorem crossBand (l:Arm s T x y U V₀ w S R) (m:e∈T)
    (a:low U V₀ η (name i e)) (c:rad (S e).1<η) (j o:Role):
    rad (cross x y (name j e) (U (name j e)) (V₀ (name j e)) (name o e))
      ≤(2*R*(2*R+3))*η:=by
  have r:=l.off m a
  have g:=product (Std.le_of_lt c) (z_link l.raw (lift_y l.raw) m i j).2
  have z:=plus g r
  rw [show (S e).1*(x (name j e)-x (name i e))+((S e).1*x (name i e)+(S e).2)=
     V₀ (name j e)-(w e).1*U (name j e) by rw [l.pass e m j];grind] at z
  have t:=product (z_link l.raw (lift_y l.raw) m o j).2 z
  rw [show (x (name j e)-x (name o e))*(V₀ (name j e)-(w e).1*U (name j e))=
      cross x y (name j e) (U (name j e)) (V₀ (name j e)) (name o e) by
      unfold cross;rw [linked l.raw m,linked l.raw m];grind,
    show 2*R*(η*(2*R)+3*η)=2*R*(2*R+3)*η by grind] at t
  exact t

def side (U V₀:V→K) (S:Quad V→K×K) (i j:Role) (η ε:K) (e:Quad V):=
  low U V₀ η (name i e) ∧ ¬low U V₀ ε (name j e) ∧ rad (S e).1<η

theorem sideCount (l:Arm s T x y U V₀ w S R) (i j:Role) (p:V):
    count T (fun e=>side U V₀ S i j η ε e ∧ name j e=p)≤
      count s (fun z=>rad (cross x y p (U p) (V₀ p) z)≤2*R*(2*R+3)*η):=by
  let F:=select T (fun e=>side U V₀ S i j η ε e ∧ name j e=p)
  obtain ⟨o,_,_,n,_⟩:=Wave.other j
  refine charge (f:=name o) (l:=F) (l.raw.gr.nd.sublist List.filter_sublist) ?_ ?_
  · intro e h
    obtain ⟨m,⟨a,_,g⟩,rfl⟩:=select_in h
    exact selected.mpr ⟨Meadow.seen l.raw m o,crossBand l m a g _ _⟩
  intro e m f k eq
  obtain ⟨z,_,eq₁⟩:=select_in m
  obtain ⟨t,_,eq₂⟩:=select_in k
  have t₀:attends e (name o f):=eq ▸ Meridian.chosen o e
  exact Variation.two_labels l.raw.gr l.raw.sh l.raw.gp z t t₀ (Meridian.chosen o f)
    (show attends e (name j f) from by rw [eq₂,←eq₁];exact Meridian.chosen j e)
    (Meridian.chosen j f) (role_distinct (l.raw.gr.g.properE _ t) n)


theorem minor (l:Arm s T x y U V₀ w S R) (i j:Role)
    (g:Normed s T x D A) (a:1≤A) (z:gain R*(A*(2*R*(2*R+3)*η))=ε) (n:0<s.length):
    D*count T (side U V₀ S i j η ε)<s.length^2:=by
  let F:=fun p=>count T (fun e=>side U V₀ S i j η ε e ∧ name j e=p)
  have bound (p:V) (_:p∈s): D*F p<s.length:=by
    apply Nat.lt_of_not_ge
    intro r
    have m:=Nat.le_trans r (Nat.mul_le_mul_left _ (sideCount (η:=η) (ε:=ε) l i j p))
    have a₀:=g.control (crossLift l.raw p (U p) (V₀ p)) _ m (by grind) (C:=2*R*(2*R+3)*η)
      (fun _ _ t=>t)
    have q:=tall l.raw l.ori a₀
    rw [z] at q
    have zero:F p=0:=by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e h
      obtain ⟨_,⟨_,u,_⟩,k⟩:=select_in h
      apply u
      rw [k]
      exact ⟨(rad_box _ _).mp q.1,(rad_box _ _).mp q.2⟩
    rw [zero,Nat.mul_zero] at r;omega
  have r:=Nat.mul_le_mul_left D (Hol.cover s T (name j) (side U V₀ S i j η ε)
    (fun _ h=>Meadow.seen l.raw h _))
  rw [←total_const] at r
  have z₀:=Hol.total_le s (fun p=>D*F p) (s.length-1)
    (fun p h=>Nat.le_sub_one_of_lt (bound p h))
  exact Nat.lt_of_le_of_lt (Nat.le_trans r z₀)
    (by rw [Nat.pow_two];exact Nat.mul_lt_mul_of_pos_left (by omega) n)

end
end Array101.Reed
#print axioms Array101.Reed.minor