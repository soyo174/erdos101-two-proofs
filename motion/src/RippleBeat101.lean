import RippleThrum101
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

variable {v₁:V→K}

theorem Pack.cap (p:Pack s Ψ W₀) (h:Space Ψ) (r:Raw s T x y w R)
    (g:Strong s T d) (ns:2≤s.length)
    (u:Sample s T x Ψ ε) (ep:0<ε) (ev:ε*(8*R+4)=1):
    (W₀.length:K)*ε^2≤(↑(2*d):K):=by
  have a:=p.orth
  have b:=bessel (d:=(s.length:K)*ε^2) (h:=fun _=>(↑(2*d):K)) a
    (fun _ _=>OrderedRing.natCast_nonneg) (fun c i hi=>by
      have j:=leverage r g ns u ep ev _ (p.blend h c) i hi
      rw [←parseval p.nd a c]
      simp only [id_eq,Semiring.one_mul]
      exact j)
  rw [Variation.const] at b
  apply Variation.drop_right (show (0:K)<(s.length:K) by have:=Net.cast1 (F:=K) (j:=s.length) (by omega);grind)
  grind

theorem Sample.widen (h:Sample s T x Ψ δ) (v:δ≤ε):Sample s T x Ψ ε:=by
  intro z m c cp b
  obtain ⟨S,a⟩:=h z m c cp b
  exact ⟨S,a.widen (OrderedRing.mul_le_mul_of_nonneg_left v cp)⟩

def widenSpace (Ψ:(V→K)→Prop) (z:V→K) (u:V→K) :Prop:=
  ∃v,Ψ v ∧ ∃c:K,u=fun p=>v p+c*z p

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Space.larger (h:Space Ψ) (z:V→K) :
    Space (widenSpace Ψ z) ∧ (∀v,Ψ v→widenSpace Ψ z v) ∧ widenSpace Ψ z z:=by
  have a (v) (m:Ψ v):widenSpace Ψ z v:=⟨v,m,0,by funext;grind⟩
  refine ⟨⟨a _ h.1,?_⟩,a,_,h.1,1,by funext;grind⟩
  rintro _ ⟨v,m,c,rfl⟩ _ ⟨w,n,d,rfl⟩ b
  exact ⟨_,h.2 v m w n b,c+b*d,by funext;grind⟩

theorem Sample.larger (h:Sample s T x Ψ ε) (l:Soft T x z₂ S δ)
    (cm:∀j∈s,Box 1 (z₂ j)) (pi:p∈s) (u:1≤rad (z₂ p)) (f:∀v,Ψ v→v p=0)
    (dp:0≤δ):Sample s T x (widenSpace Ψ z₂) (ε+ε+δ):=by
  rintro _ ⟨v,m,c,rfl⟩ b bp k
  have a:Box b (v p+c*z₂ p):=k p pi
  rw [f _ m,show (0:K)+c*z₂ p=c*z₂ p by grind,←rad_box,mag_mul] at a
  have q:rad c≤b:=by
    have :=OrderedRing.mul_le_mul_of_nonneg_left u (mag_nonneg c)
    grind
  have b₁ (j) (t:j∈s):Box (b+b) (v j):=by
    have u:=(rad_box _ _).mp (product q ((rad_box _ _).mpr (cm _ t)))
    have w:=k _ t
    unfold Box at *;grind
  obtain ⟨S',j⟩:=h v m (b+b) (by grind) b₁
  exact ⟨_,(j.add (l.smul c)).widen (by
    have :=OrderedRing.mul_le_mul_of_nonneg_right q dp;grind)⟩

end
end Array101.Ripple
#print axioms Array101.Ripple.Sample.larger