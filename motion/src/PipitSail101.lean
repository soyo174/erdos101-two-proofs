import PipitGauge101
namespace Array101.Pipit
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v : K}
  {l l' : List K}

open Aperture101.Motion.Pendulum
variable {P Q H D:Pen K} {X Y:Role→K} {m n k:Nat} {i j o:Role}


structure Flow (F:K→Prop) (D:Pen K) (s t w a b:K) (P:Pen K) :Prop where
  fix:P.quiet F
  line:P s=0 ∧ P t=0
  low:P w=0
  speed:P (D s)=a ∧ P (D t)=b

theorem flow_of
    (p:Pulse F D s t x w y a P) (q:Pulse F D s t y w x b Q)
    (g:a≠0) (j:b≠0) (e:x≠y) (u v:K):
    ∃Z:Pen K,Flow F D s t w u v Z ∧ Z x=a⁻¹*(u*x+v) ∧ Z y=b⁻¹*(u*y+v):=by
  let L:Pen K:=(P.times (a⁻¹*(u*x+v))).plus Q (b⁻¹*(u*y+v))
  have dx:L (D s)*x+L (D t)=u*x+v:=by
    have m:=p.norm
    have n:=q.still
    have eq:=Field.mul_inv_cancel g
    simp only [L,Pen.plus,Pen.times];grind
  have dy:L (D s)*y+L (D t)=u*y+v:=by
    have m:=q.norm
    have n:=p.still
    have eq:=Field.mul_inv_cancel j
    simp only [L,Pen.plus,Pen.times];grind
  refine ⟨L,⟨(p.fix.times _).add q.fix _,⟨?_,?_⟩,?_,by grind⟩,?_,?_⟩
  · simp only [L,Pen.plus,Pen.times,p.left,q.left];grind
  · simp only [L,Pen.plus,Pen.times,p.right,q.right];grind
  · simp only [L,Pen.plus,Pen.times,p.low,q.low];grind
  · simp only [L,Pen.plus,Pen.times,p.pivot,q.frozen];grind
  simp only [L,Pen.plus,Pen.times,p.frozen,q.pivot];grind

structure Wind (F:K→Prop) (D:Pen K) (s t w:K) (P Q:Pen K) :Prop where
  left:Flow F D s t w 1 0 P
  right:Flow F D s t w 0 1 Q

theorem Wind.along (h:Wind F D s t w P Q) (p:Pulse F D s t x w z b H)
    (e:x≠z) (j:Sight F D s t x w z)
    (px:P x=b⁻¹*x) (qx:Q x=b⁻¹) (m:b≠0):
    P z=z*Q z:=by
  let U:Pen K:=P.minus Q z
  have g:U (D s)=1:=by simp only [U,Pen.minus,h.left.speed.1,h.right.speed.1];grind
  have g':U (D t)=0-z:=by simp only [U,Pen.minus,h.left.speed.2,h.right.speed.2];grind
  let W:Pen K:=U.minus H (b⁻¹*(x-z))
  have d:W.quiet F:=(h.left.fix.sub h.right.fix z).sub p.fix _
  have a:W s=0:=by
    simp only [W,U,Pen.minus,h.left.line.1,h.right.line.1,p.left];grind
  have a':W t=0:=by
    simp only [W,U,Pen.minus,h.left.line.2,h.right.line.2,p.right];grind
  have v:W x=0:=by simp only [W,U,Pen.minus,px,qx,p.pivot];grind
  have u:W w=0:=by simp only [W,U,Pen.minus,h.left.low,h.right.low,p.low];grind
  have g₁:=p.norm
  have g₂:=p.still
  have c:=Field.mul_inv_cancel m
  have d₁:W (D s)=0:=by simp only [W,Pen.minus,g];grind
  have d₂:W (D t)=0:=by simp only [W,Pen.minus,g'];grind
  have l:=j.test d (by simp [a,a',u,v,d₁,d₂])
  simp only [W,U,Pen.minus,p.frozen] at l;grind

theorem Rain.wind (r:Rain D F X Y s t a k i o) (r':Rain D F X Y s t b k j o)
    (h:Board D F X Y n s t) (e:i≠j) (e':i≠o) (e₀:j≠o)
    (v:∀l:Role,l≠i→l≠o→Sight F D s t (X i) (X o) (X l))
    (f:Sight F D s t (X j) (X o) (X i)):
    ∃P Q:Pen K,Wind F D s t (X o) P Q ∧ Q (X i)=a⁻¹ ∧ Q (X j)=b⁻¹ ∧
      ∀l:Role,P (X l)=X l*Q (X l):=by
  obtain ⟨L,l⟩:=r.drop _ e e₀
  obtain ⟨M,u⟩:=r'.drop _ e.symm e'
  have m:=l.proper f (h.diff _ _ e)
  have n:=u.proper (v _ e.symm e₀) (h.diff _ _ e.symm)
  obtain ⟨P,p,px,_⟩:=flow_of l u m n (h.diff _ _ e) 1 0
  obtain ⟨Q,q,qx,qy⟩:=flow_of l u m n (h.diff _ _ e) 0 1
  have z:Q (X i)=a⁻¹:=by grind
  have w:Wind F D s t (X o) P Q:=⟨p,q⟩
  refine ⟨P,Q,w,z,by grind,?_⟩
  intro l
  by_cases c:l=i
  · subst l;grind
  by_cases d:l=o
  · subst l;rw [p.low,q.low];grind
  obtain ⟨T,g⟩:=r.drop l (Ne.symm c) d
  exact w.along g (h.diff _ _ (Ne.symm c)) (v _ c d) (by grind) z m

end
end Array101.Pipit
#print axioms Array101.Pipit.Rain.wind