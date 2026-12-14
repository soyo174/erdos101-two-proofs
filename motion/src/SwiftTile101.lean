import SwiftComp101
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


structure Tile (K:Type) where
  l:K
  m:K
  n:K
  u:K
  v:K
  w:K

def Tile.paint (A:Tile K) (x y:K):K:=A.l*x*x+2*A.m*x*y+A.n*y*y+A.u*x+A.v*y+A.w

def Tile.pole (A:Tile K) (a b c:K):K:=A.l*a*a+2*A.m*a*b+A.n*b*b-A.u*a*c-A.v*b*c+A.w*c*c

def Tile.fits (A:Tile K) (F:K→Prop):Prop:=F A.l ∧ F A.m ∧ F A.n ∧ F A.u ∧ F A.v ∧ F A.w

def portrait (P Q:Pen K) (x y w:K):Tile K:=
  ⟨P (P w),P (Q w),Q (Q w),2*(P w-P (P w)*x-P (Q w)*y),2*(Q w-P (Q w)*x-Q (Q w)*y),
    2*w-2*x*P w-2*y*Q w+hess P Q w x y⟩

theorem portrait_pole
    (e:hess P Q w (a+c*x) (b+c*y)-2*c*((a+c*x)*P w+(b+c*y)*Q w)+2*c*c*w=0):
    (portrait P Q x y w).pole a b c=0:=by
  simp only [portrait,Tile.pole,hess] at *
  grind

theorem portrait_paint (f:X w=P w+s*Q w) (j:X (X w)=P (P w)+2*s*P (Q w)+s*s*Q (Q w))
    (x₁:y=s*x+t) (x₂:v=s*u+t)
    (e:2*z=2*w+2*(u-x)*X w+(u-x)*(u-x)*X (X w)):
    (portrait P Q x y w).paint u v=2*z:=by
  simp only [portrait,Tile.paint,hess]
  rw [x₁,x₂,e]
  rw [j,f]
  grind

theorem Sky.caps (h:Sky F D g s t) (i:Role) (m:Map2 F (g i).x (g i).y P Q)
    (l:Grid F (g i) s t X Z) (ww:Land F (g i) w) (e:X (X (X w))=0):
    P (P (P w))=0 ∧ P (P (Q w))=0 ∧ P (Q (Q w))=0 ∧ Q (Q (Q w))=0:=by
  obtain ⟨S,p,r⟩:=h.shift i
  obtain ⟨f,_,j,_⟩:=l.flow (h.col _)
  rw [m.fly f l.xx j l.tied.1 ww] at e
  have c:=S.cubic h.ch r (p (m.first (m.first (m.first ww))))
    (a:=P (P (P w))) (b:=3*P (P (Q w))) (c:=3*P (Q (Q w))) (d:=Q (Q (Q w)))
    (by rw [S.mul,S.three,p (m.first (m.first (m.second ww)))];grind)
    (by rw [S.mul,S.three,p (m.first (m.second (m.second ww)))];grind)
    (p (m.second (m.second (m.second ww)))) e
  have three:=notThree h.ch
  exact ⟨c.1,mul_cancel_left three (by grind),mul_cancel_left three (by grind),c.2.2.2⟩

theorem Map2.portrait (m:Map2 F x y P Q) (ch:Unramified K)
    (a:Base F) (b:∀i,Dep F i→F i) (e:Arena F [x,y] w)
    (third:P (P (P w))=0 ∧ P (P (Q w))=0 ∧ P (Q (Q w))=0 ∧ Q (Q (Q w))=0):
    (Swift.portrait P Q x y w).fits F:=by
  obtain ⟨u,v,n,o⟩:=third
  have z:Q (P (P w))=0:=by rw [←m.comm (m.first e),←m.comm e,v]
  have j:Q (P (Q w))=0:=by rw [←m.comm (m.second e),n]
  have h:=Arena.base F [x,y]
  have r:=m.first e
  have t:=m.second e
  have s:=m.first r
  have g:=m.first t
  have l:=m.second t
  have x₀:=Arena.has F (show x∈[x,y] by simp)
  have y₀:=Arena.has F (show y∈[x,y] by simp)
  have two:Arena F [x,y] 2:=by rw [show (2:K)=1+1 by grind];exact h.add h.one h.one
  refine ⟨m.constant ch a b s u z,m.constant ch a b g v j,m.constant ch a b l n o,?_,?_,?_⟩
  · apply m.constant ch a b (h.mul two (h.sub (h.sub r (h.mul s x₀)) (h.mul g y₀)))
    · simp only [P.mul,P.sub,P.two,u,v,m.xx,m.xy];grind
    simp only [Q.mul,Q.sub,Q.two,z,j,m.yx,m.yy,←m.comm e];grind
  · apply m.constant ch a b (h.mul two (h.sub (h.sub t (h.mul g x₀)) (h.mul l y₀)))
    · simp only [P.mul,P.sub,P.two,v,n,m.xx,m.xy];grind
    simp only [Q.mul,Q.sub,Q.two,j,o,m.yx,m.yy];grind
  have r₂:Arena F [x,y] (hess P Q w x y):=h.add (h.add
    (h.mul (h.mul x₀ x₀) s) (h.mul (h.mul (h.mul two x₀) y₀) g)) (h.mul (h.mul y₀ y₀) l)
  apply m.constant ch a b (h.add (h.sub (h.sub (h.mul two e) (h.mul (h.mul two x₀) r))
    (h.mul (h.mul two y₀) t)) r₂)
  · simp only [hess,P.mul,P.add,P.sub,P.two,u,v,n,m.xx,m.xy];grind
  simp only [hess,Q.mul,Q.add,Q.sub,Q.two,z,j,o,m.yx,m.yy,←m.comm e];grind

end
end Array101.Swift

#print axioms Array101.Swift.Map2.portrait