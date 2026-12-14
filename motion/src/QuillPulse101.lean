import QuillSeed101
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

theorem launch (q:Raw s T x y w R) (l:Soft T x z₂ S δ)
    (ep:0<ε) (ev:ε*(32*R^2+8*R+4)=1) (ed:δ≤ε)
    (g:Strong s T d) (ns:2≤s.length) (p:V) (sp:p∈s) (u₀:1≤rad (z₂ p)):
    s.length≤2*d*count s (fun j=>¬Box ε (z₂ j)):=by
  let E:=Hol.select T (link (·=p))
  have a:=g (·=p)
  have j:=Abel.cntSplit s (·=p)
  rw [singlemem q.gr.nv sp,Nat.one_mul] at a
  rw [singlemem q.gr.nv sp] at j
  have b:s.length≤2*d*E.length:=by
    rw [Nat.mul_assoc];unfold E;change _≤2*(d*count _ _);omega
  let H:=Hol.select s (fun j=>¬Box ε (z₂ j))
  have pair (e:Quad V) : ∃r:V,e∈E→r∈H ∧ attends e r ∧ r≠p:=by
    by_cases u:e∈E
    · obtain ⟨he,i,_,eq,_⟩:=select_in u
      have nb (k:Role) (n:k≠i):name k e≠p:=eq ▸ role_distinct (q.gr.g.properE _ he) n
      obtain ⟨k,n,ak⟩:=Soft.neighbor q l he ep ev ed (i:=i) (by rw [eq];exact u₀)
      exact ⟨_,fun _=>⟨selected.mpr ⟨Meadow.seen q he k,ak⟩,Meridian.chosen k e,nb k n⟩⟩
    exact ⟨p,fun h=>False.elim (u h)⟩
  have info (e:Quad V) (he:e∈E): attends e p:=by
    obtain ⟨_,i,_,eq,_⟩:=select_in he;rw [←eq];exact Meridian.chosen i e
  let f:=fun e=>(pair e).choose
  have y (e:Quad V) (he:e∈E):= (pair e).choose_spec he
  have n:E.length≤H.length:=by
    refine Abel.charge (m:=H) (f:=f) (q.gr.nd.sublist List.filter_sublist)
      (fun _ h=>(y _ h).1) ?_
    intro e he i hi eq
    have z₁:attends e (f i):=eq ▸ (show attends e (f e) from (y _ he).2.1)
    exact Variation.two_labels q.gr q.sh q.gp (select_in he).1 (select_in hi).1 z₁
      (y _ hi).2.1 (info _ he) (info _ hi) (y _ hi).2.2
  exact Nat.le_trans b (Nat.mul_le_mul_left _ n)

def Sample (s:List V) (T:List (Quad V)) (x:V→K) (Ψ:(V→K)→Prop) (ε:K):Prop:=
  ∀z,Ψ z→∀c:K,0≤c→(∀i∈s,Box c (z i))→∃S,Soft T x z S (c*ε)

theorem leverage (r:Raw s T x y w R) (g:Strong s T d) (ns:2≤s.length)
    (u:Sample s T x Ψ ε) (ep:0<ε) (ev:ε*(32*R^2+8*R+4)=1) (z:V→K) (hz:Ψ z)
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
end Array101.Quill
#print axioms Array101.Quill.leverage