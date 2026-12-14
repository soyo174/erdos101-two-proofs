import SwiftThird101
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


theorem mul_cancel_left (n:a≠0) (e:a*b=a*c):b=c:=by
  have q:=congrArg (fun i=>a⁻¹*i) e
  simp only [←Semiring.mul_assoc,Field.inv_mul_cancel n,Semiring.one_mul] at q
  exact q

theorem Map2.bend (a:Map2 F x y X Z) (e:Arena F [x,y] u) (i:X b=0) (j:Z b=0):
    (X.plus Z b) ((X.plus Z b) u) =
    X (X u)+2*b*X (Z u)+b*b*Z (Z u):=by
  have c:=a.comm e
  simp only [Pen.plus,X.add,Z.add,X.mul,Z.mul,i,j]
  grind

theorem Map2.cube (a:Map2 F x y X Z) (e:Arena F [x,y] u):
    (X.plus Z 1) ((X.plus Z 1) ((X.plus Z 1) u)) =
    X (X (X u))+3*X (X (Z u))+3*X (Z (Z u))+Z (Z (Z u)):=by
  have c:=a.comm e
  have d:=a.comm (a.first e)
  have f:=a.comm (a.second e)
  rw [a.bend e X.one Z.one]
  simp only [Pen.plus,X.add,Z.add,X.mul,Z.mul,X.one,Z.one,X.two,Z.two]
  grind

structure Curve (p:Mark K) (s:K) (X Z:Pen K):Prop where
  xx:X (X (p.acc s))=0
  xz:X (Z (p.acc s))=X (X p.u)
  zz:Z (Z (p.acc s))=4*X (Z p.u)
  flat:Z (Z p.u)=0
  third:X (X (X p.u))=0
  mixed:X (X (Z p.u))=0

theorem Sky.bend (h:Sky F D g s t) (k:Fiber F (g i₁) s z P)
    (l:Fiber F (g i₂) s w Q) (d:i₁≠i₂)
    (a:Grid F (g i₂) s t X Z) (m:X.quiet (Own F (g i₁))) (n:Z.quiet (Own F (g i₁))):
    Curve (g i₂) s X Z:=by
  obtain ⟨R,S,b,u,v⟩:=h.grid d k
  have r:=k.stage (h.col _)
  have r':=l.stage (h.col _)
  obtain ⟨xs,xt,zs,zt⟩:=a.tied
  have f:=m.stage xs xt
  have j:=n.stage zs zt
  have base:=Arena.base (Gen F [s,t]) [(g i₂).x,(g i₂).vel s]
  obtain ⟨uw,gg⟩:=l.ready (h.col _)
  obtain ⟨_,w₀,x₀⟩:=h.third b u v r r' f a.first a.xx a.xy X.one X.zero base.one base.zero
  obtain ⟨_,_,y₀⟩:=h.third b u v r r' j a.second a.yx a.yy Z.zero Z.one base.zero base.one
  have zz:Z (Z (g i₂).u)=0:=by have t₂:=notTwo h.ch;grind
  have step:∀β:K,Stage F (g i₂) s t β→X β=0→Z β=0→
      (X.plus Z β) ((X.plus Z β) ((X.plus Z β) (g i₂).u))=0 ∧
      (X (X ((g i₂).acc s))+2*β*X (Z ((g i₂).acc s))+β*β*Z (Z ((g i₂).acc s)))=
      2*β*(X (X (g i₂).u)+2*β*X (Z (g i₂).u)):=by
    intro β hm bx bz
    have e:(X.plus Z β) (g i₂).x=1:=by simp only [Pen.plus,a.xx,a.yx];grind
    have o:(X.plus Z β) ((g i₂).vel s)=β:=by simp only [Pen.plus,a.xy,a.yy];grind
    obtain ⟨_,t₁,t₂⟩:=h.third b u v r r' (f.add j β) (a.first.add a.second hm base)
      e o (Pen.one _) (by simp only [Pen.plus,bx,bz];grind) base.one hm
    rw [a.bend gg bx bz,a.bend uw bx bz,zz] at t₂
    exact ⟨t₁,by grind⟩
  obtain ⟨e,h₀⟩:=step 1 base.one X.one Z.one
  have h₁:=(step (0-1) (base.sub base.zero base.one)
    (by rw [X.sub,X.zero,X.one];grind) (by rw [Z.sub,Z.zero,Z.one];grind)).2
  rw [a.cube uw,zz,X.zero,Z.zero] at e
  have t₂:=notTwo h.ch
  have t₃:=notThree h.ch
  have u₂:2*(2*X (Z ((g i₂).acc s)))=2*(2*X (X (g i₂).u)):=by grind
  have eq:X (Z ((g i₂).acc s))=X (X (g i₂).u):=by
    have w:2*X (Z ((g i₂).acc s))=2*X (X (g i₂).u):=by
      exact mul_cancel_left t₂ u₂
    exact mul_cancel_left t₂ w
  exact ⟨by grind,eq,by grind,zz,w₀,by grind⟩


theorem Sec.taylor {G A J E:K} (k:Sec w z G A (X G) (Z G-2*X A) (Z A) J E)
    (p:P w=0) (q:P z=0-1) (i:P J=0) (j:P E=0)
    (u:P A=Z A) (v:P G=Z G) (m:P (X G)=X (X A))
    (n:P (Z G)=4*X (Z A)) (r:P (Z A)=0) (o:P (X A)=X (Z A)):
    2*E=2*A+2*w*X A+2*z*Z A+w*w*X (X A)+2*w*z*X (Z A):=by
  unfold Sec at k
  have d:=congrArg P.fn k
  simp only [P.sub,P.add,P.mul,P.two,p,q,i,j,u,v,m,n,r,o] at d
  grind

theorem Sky.spread (h:Sky F D g s t) (k:Fiber F (g i₁) s z P)
    (a:Grid F (g i₁) s t X Z) (e:Curve (g i₁) s X Z) (j:Role):
    2*(g j).u=2*(g i₁).u+2*((g j).x-(g i₁).x)*X (g i₁).u+
      2*((g j).vel s-(g i₁).vel s)*Z (g i₁).u+
      ((g j).x-(g i₁).x)*((g j).x-(g i₁).x)*X (X (g i₁).u)+
      2*((g j).x-(g i₁).x)*((g j).vel s-(g i₁).vel s)*X (Z (g i₁).u):=by
  by_cases d:i₁=j
  · rw [d];grind
  obtain ⟨A,B,b,_,n⟩:=h.grid d k
  have u:=(b.localize a).2
  obtain ⟨ax,_,au,_,al,am⟩:=n.at_mark
  have f:=b.tied.2.2.1
  have o:B ((g j).vel s)=0:=n.stage f b.tied.2.2.2 (Arena.has _ (by simp))
  obtain ⟨v,w⟩:=k.ready (h.col _)
  exact (h.secant i₁ j a).taylor (P:=B) (by rw [B.sub,ax,b.yx];grind)
    (by rw [B.sub,o,b.yy]) (by rw [Mark.acc,B.sub,B.mul,am,al,f];grind)
    au (u v) (u w) ((u (a.first w)).trans ((a.comm w).symm.trans e.xz))
    ((u (a.second w)).trans e.zz) ((u (a.second v)).trans e.flat)
    ((u (a.first v)).trans (a.comm v).symm)

end
end Array101.Swift

#print axioms Array101.Swift.Sky.spread