import RipplePower101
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

open Variation (tot tc tn nn mono same single parseval bessel rms)
variable {p:V} {F:List V} {v₁' v₂:V→K} {Ψ:(V→K)→Prop} {C:K}
  {W₀:List (V→K)} {z₃:V→K}

theorem Soft.smul (u:Soft T x z₂ S δ) (c:K):
    Soft T x (fun p=>c*z₂ p) (fun e=>(c*(S e).1,c*(S e).2)) (rad c*δ):=by
  intro e he i
  have h:=product (Std.le_refl (rad c)) ((rad_box _ _).mpr (u e he i))
  rw [rad_box] at h
  dsimp only;unfold Box at *;grind

theorem Soft.add {S':Quad V→K×K} (u:Soft T x z₂ S δ) (v:Soft T x z₃ S' ε):
    Soft T x (fun p=>z₂ p+z₃ p) (fun e=>((S e).1+(S' e).1,(S e).2+(S' e).2)) (δ+ε):=by
  intro e he i
  have h:=Reed.plus ((rad_box _ _).mpr (u e he i)) ((rad_box _ _).mpr (v e he i))
  rw [rad_box] at h
  dsimp only;unfold Box at *;grind

def Sample (s:List V) (T:List (Quad V)) (x:V→K) (Ψ:(V→K)→Prop) (ε:K):Prop:=
  ∀z,Ψ z→∀c:K,0≤c→(∀i∈s,Box c (z i))→∃S,Soft T x z S (c*ε)

theorem tot_cut (s:List V) (z:V→K) (P:V→Prop) (a:∀i∈s, P i→ε≤rad (z i))
    (e:0≤ε): (count s P:K)*ε^2≤tot s (fun i=>z i^2):=by
  induction s with
  | nil=>simp [count];grind
  | cons i s ih=>
    have u:=ih (fun j h=>a _ (List.mem_cons_of_mem _ h))
    rw [tc]
    by_cases l:P i
    · have b:=a i List.mem_cons_self l
      have w:=OrderedRing.mul_le_mul_of_nonneg_left b (mag_nonneg (z i))
      have w':=OrderedRing.mul_le_mul_of_nonneg_right b e
      have q:rad (z i)*rad (z i)=z i^2:=by unfold rad;split <;>grind
      rw [show count (i::s) P=count s P+1 by simp [count,l],Semiring.natCast_succ]
      grind
    have h:=OrderedRing.sq_nonneg (a:=z i)
    rw [show count (i::s) P=count s P by simp [count,l]];grind

theorem leverage (r:Raw s T x y w R) (g:Strong s T d) (ns:2≤s.length)
    (u:Sample s T x Ψ ε) (ep:0<ε) (ev:ε*(8*R+4)=1) (z:V→K) (hz:Ψ z)
    (p:V) (hp:p∈s):
    ((s.length:K)*ε^2)*(z p)^2 ≤ (↑(2*d):K) * tot s (fun i=>z i^2):=by
  obtain ⟨b,bp,m,o⟩:=extreme z s
  obtain ⟨S,L⟩:=u z hz b bp m
  have z0:0≤ (↑(2*d):K)*tot s (fun i=>z i^2):=
    OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (nn fun _ _=>OrderedRing.sq_nonneg)
  rcases o with u|⟨i,hi,eq⟩
  · have h:=m _ hp;unfold Box at h; rw [show z p=0 by grind];grind
  by_cases un:b=0
  · have h:=m _ hp;unfold Box at h; rw [show z p=0 by grind];grind
  obtain ⟨c,c₀,cb⟩:=scale_down (show 0<b by grind) (show (0:K)<1 by grind)
  have rc:rad c=c:=by unfold rad;grind
  have a:=L.smul c
  rw [rc,←Semiring.mul_assoc,cb,Semiring.one_mul] at a
  have v:=launch r a ep ev (Std.le_refl _) g ns i hi (by rcases eq with e|e <;>rw [e]<;>unfold rad <;>grind)
  have l:=tot_cut s z (fun j=>¬Box ε (c*z j)) (ε:=ε*b) (fun j _ h=>by
    have y:=OrderedRing.mul_le_mul_of_nonneg_right
      (show ε≤rad (c*z j) by rw [←rad_box] at h;grind) bp
    rw [mag_mul,rc,show c*rad (z j)*b=rad (z j) by grind] at y;exact y) (OrderedRing.mul_nonneg (Std.le_of_lt ep) bp)
  have t:=Reed.cast_le (K:=K) v
  rw [Semiring.natCast_mul] at t
  have f:=OrderedRing.mul_le_mul_of_nonneg_right t (OrderedRing.sq_nonneg (a:=ε*b))
  have h:=OrderedRing.mul_le_mul_of_nonneg_left l (OrderedRing.natCast_nonneg (a:=2*d))
  have u₀: (z p)^2≤b^2:=by
    have d:=m _ hp;unfold Box at d
    have v:=OrderedRing.mul_nonneg (show 0≤b-z p by grind) (show 0≤b+z p by grind);grind
  have a₀:=OrderedRing.mul_le_mul_of_nonneg_left u₀
    (OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (a:=s.length)) (OrderedRing.sq_nonneg (a:=ε)))
  grind
end
end Array101.Ripple
#print axioms Array101.Ripple.leverage