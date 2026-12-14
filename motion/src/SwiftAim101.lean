import SwiftCurve101
namespace Array101.Swift
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

variable {P Q H D:Pen K} {p q o:Mark K} {Y:K→K}

variable {g:Role→Mark K} {i₁ i₂ i₃:Role} {σ τ ρ η:K}

variable {X Z Y₁ Y₂:Pen K} {α β ψ φ:K}


theorem Sky.shift (h:Sky F D g s t) (i:Role):∃P:Pen K,P.quiet (Land F (g i)) ∧ P s=1:=by
  obtain ⟨P,m,d⟩:=h.slope i
  exact ⟨P.times (P s)⁻¹,m.land.times _,Field.inv_mul_cancel d⟩

theorem Pen.quadratic (P:Pen K) (ch:Unramified K) (r:P s=1) (x:P a=0) (y:P b=0)
    (z:P c=0) (e:a+s*b+s*s*c=0):a=0 ∧ b=0 ∧ c=0:=by
  have f:=congrArg P.fn e
  simp only [P.add,P.mul,x,y,z,r,P.zero] at f
  have k:b+2*s*c=0:=by grind
  have j:=congrArg P.fn k
  simp only [P.add,P.mul,y,z,r,P.zero,P.two] at j
  have g:=notTwo ch
  grind

theorem Pen.cubic (P:Pen K) (ch:Unramified K) (r:P s=1) (x:P a=0) (y:P b=0)
    (z:P c=0) (u:P d=0) (e:a+s*b+s*s*c+s*s*s*d=0):a=0 ∧ b=0 ∧ c=0 ∧ d=0:=by
  have f:=congrArg P.fn e
  simp only [P.add,P.mul,x,y,z,u,r,P.zero] at f
  have l:P (2*c)=0:=by rw [P.mul,P.two,z];grind
  have m:P (3*d)=0:=by rw [P.mul,P.three,u];grind
  have k:=P.quadratic ch r y l m (by grind)
  have g:=notTwo ch
  have h:=notThree ch
  have h₁:c=0:=mul_cancel_left g (by grind)
  have h₂:d=0:=mul_cancel_left h (by grind)
  grind

theorem Map2.constant (m:Map2 F x y P Q) (ch:Unramified K) (a:Base F)
    (b:∀i,Dep F i→F i) (c:Arena F [x,y] w) (i:P w=0) (j:Q w=0):F w:=by
  apply b w
  apply Know.dep ch a
  intro R r
  rw [m.expand r c,i,j];grind

theorem Map2.sight (m:Map2 F x y P Q) (u:H.quiet F) (r:H x=1) (v:H y=s)
    (c:Arena F [x,y] w):H w=P w+s*Q w:=by rw [m.expand u c,r,v];grind

theorem Map2.glide (m:Map2 F x y P Q) (u:H.quiet F) (r:H x=1) (v:H y=s)
    (i:H s=0) (c:Arena F [x,y] w):H (H w)=P (P w)+2*s*P (Q w)+s*s*Q (Q w):=by
  rw [m.sight u r v c,H.add,H.mul,i,m.sight u r v (m.first c),m.sight u r v (m.second c)]
  have k:=m.comm c
  grind

theorem Map2.fly (m:Map2 F x y P Q) (u:H.quiet F) (r:H x=1) (v:H y=s)
    (i:H s=0) (c:Arena F [x,y] w):
    H (H (H w))=P (P (P w))+s*(3*P (P (Q w)))+s*s*(3*P (Q (Q w)))+s*s*s*Q (Q (Q w)):=by
  rw [m.glide u r v i c,H.add,H.add,H.mul,H.mul,H.mul,H.mul,H.two,i,
    m.sight u r v (m.first (m.first c)),m.sight u r v (m.first (m.second c)),
    m.sight u r v (m.second (m.second c))]
  have k:=m.comm c
  have k₁:=m.comm (m.first c)
  have k₂:=m.comm (m.second c)
  grind

theorem Grid.flow (m:Grid F p s t X Z) (a:p.y=s*p.x+t):
    X.quiet F ∧ Z.quiet F ∧ X p.y=s ∧ Z p.y=0:=by
  have l:=X.along a
  have k:=Z.along a
  obtain ⟨b,c,d,e⟩:=m.tied
  rw [b,c,m.xx] at l
  rw [d,e,m.yx] at k
  exact ⟨m.fst.nest (Gen.sub _ _),m.snd.nest (Gen.sub _ _),by grind,by grind⟩


theorem Pen.kill_inv (P:Pen K) (n:x≠0):P (x⁻¹)=0-P x*x⁻¹*x⁻¹:=by
  apply mul_cancel_left n
  have a:=P.mul x (x⁻¹)
  rw [Field.mul_inv_cancel n,P.one] at a
  have b:=Field.mul_inv_cancel n
  calc
    x*P (x⁻¹)=0-P x*x⁻¹:=by grind
    _=x*(0-P x*x⁻¹*x⁻¹):=by grind

theorem Pen.inverse_curve (P:Pen K) (e:x*y=1) (k:P (P x)=0):
    2*P y*P y=y*P (P y):=by
  have a:=congrArg P.fn e
  have b:=congrArg P.fn a
  simp only [P.mul,P.add,P.one,k,P.zero] at a b
  have t:=congrArg (fun p=>p*y) a
  have w:=congrArg (fun p=>p*y*y) b
  have j:P x*y*y=0-P y:=by grind
  have l:2*(P x*y*y)*P y+(x*y)*y*P (P y)=0:=by grind
  rw [j,e] at l
  grind

theorem axis_poly (P:Pen K) (ch:Unramified K) (r:P s=1)
    (k:P w=0) (i:P u=0) (j:P v=0) (x:P a=0) (y:P b=0) (z:P c=0)
    (e:2*(u+s*v)*(u+s*v)=(w-s)*(a+2*s*b+s*s*c)):
    c=0 ∧ u+w*v=0:=by
  have eq:=P.cubic ch r
    (a:=2*u*u-w*a) (b:=4*u*v-2*w*b+a) (c:=2*v*v-w*c+2*b) (d:=c)
    (by simp only [P.sub,P.mul,P.two,k,i,x];grind)
    (by simp only [P.sub,P.mul,P.add,P.two,k,i,j,x,y,show P 4=0 by
      rw [show (4:K)=2+2 by grind,P.add,P.two];grind];grind)
    (by simp only [P.sub,P.mul,P.add,P.two,k,j,z,y];grind)
    z (by grind)
  have m:2*(u+w*v)*(u+w*v)=(w-w)*(a+2*w*b+w*w*c):=by
    calc
      _=(w-w)*(a+2*w*b+w*w*c)+((2*u*u-w*a)+w*(4*u*v-2*w*b+a)+
        w*w*(2*v*v-w*c+2*b)+w*w*w*c):=by grind
      _=_:=by rw [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2];grind
  have z₂:=notTwo ch
  have q:(u+w*v)*(u+w*v)=0:=mul_cancel_left z₂ (by grind)
  exact ⟨eq.2.2.2,by grind⟩

end
end Array101.Swift

#print axioms Array101.Swift.axis_poly