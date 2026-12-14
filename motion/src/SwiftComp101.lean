import SwiftShadow101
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


def hess (P Q:Pen K) (w A B:K):K:=A*A*P (P w)+2*A*B*P (Q w)+B*B*Q (Q w)

theorem Sky.polDir (h:Sky F D g s t) (i:Role)
    (m:Map2 F (g i).x (g i).y P Q) (l:Grid F (g i) s t X Z)
    (wu:Land F (g i) u) (wv:Land F (g i) v) (ww:Land F (g i) w)
    (z:X v-s*X u=X (X w)) (q:H.quiet F):
    H (g i).x*H v-H (g i).y*H u=hess P Q w (H (g i).x) (H (g i).y):=by
  obtain ⟨S,p,r⟩:=h.shift i
  obtain ⟨f,_,j,_⟩:=l.flow (h.col _)
  rw [m.sight f l.xx j wv,m.sight f l.xx j wu,m.glide f l.xx j l.tied.1 ww] at z
  have e:=S.quadratic h.ch r (a:=P v-P (P w)) (b:=Q v-P u-2*P (Q w)) (c:=0-Q u-Q (Q w))
    (by rw [S.sub,p (m.first wv),p (m.first (m.first ww))];grind)
    (by rw [S.sub,S.sub,S.mul,S.two,p (m.second wv),p (m.first wu),p (m.first (m.second ww))];grind)
    (by rw [S.sub,S.sub,S.zero,p (m.second wu),p (m.second (m.second ww))];grind) (by grind)
  rw [m.expand q wv,m.expand q wu,hess]
  grind

theorem Beam.bearing (d:Beam F p s a b c H) (m:D.stable F)
    (x:p.u=D p.x) (y:p.v=D p.y):
    (H.bracket D).quiet F ∧ (H.bracket D) p.x=a+c*p.x ∧ (H.bracket D) p.y=b+c*p.y:=by
  refine ⟨?_,?_,?_⟩
  · intro i z
    change H (D i)-D (H i)=0
    rw [d.fix (m z),d.fix z,D.zero];grind
  · change H (D p.x)-D (H p.x)=_
    rw [←x,d.du,d.ax,D.zero];grind
  change H (D p.y)-D (H p.y)=_
  rw [←y,d.dv,d.ay,D.zero];grind

theorem Beam.spin (d:Beam F p s a b c H) (m:D.stable F)
    (x:p.u=D p.x) (y:p.v=D p.y) (l:p.l=D p.u) (k:p.m=D p.v):
    (b+c*p.y)*H.adj p.l p.u c-(a+c*p.x)*H.adj p.m p.v c=
    (H.bracket D) (p.shade a b c)-4*c*p.shade a b c-
      ((a+c*p.x)*(D b+D c*p.y)-(b+c*p.y)*(D a+D c*p.x)):=by
  have w:H (p.shade a b c)=0:=by
    simp only [Mark.shade,H.sub,H.add,H.mul,d.fix d.wa,d.fix d.wb,d.fix d.wc,d.ax,d.ay,d.du,d.dv]
    grind
  have e:(H.bracket D) (p.shade a b c)=H (D (p.shade a b c)):=by
    change H (D (p.shade a b c))-D (H (p.shade a b c))=_
    rw [w,D.zero];grind
  rw [e]
  simp only [Mark.shade,Pen.adj,D.sub,D.add,D.mul,←x,←y,←l,←k,H.sub,H.add,H.mul,d.ax,d.ay,
    d.fix d.wa,d.fix d.wb,d.fix d.wc,d.fix (m d.wa),d.fix (m d.wb),d.fix (m d.wc),d.du,d.dv]
  grind

theorem Map2.second_app (m:Map2 F x y P Q) (u:H.quiet F) (k:Arena F [x,y] w)
    (a:H (H x)=c*H x) (b:H (H y)=c*H y):
    H (H w)=c*H w+hess P Q w (H x) (H y):=by
  have e:=congrArg H.fn (m.expand u k)
  rw [H.add,H.mul,H.mul,a,b,m.expand u (m.first k),m.expand u (m.second k),←m.comm k] at e
  have f:=m.expand u k
  unfold hess
  grind

theorem Pen.final_spin (ch:Unramified K) (R:Pen K)
    (fa:R a=0) (fb:R b=0) (fc:R c=0) (fd:R d=0) (fe:R e=0) (ff:R r=0)
    (x₀:R x=a+c*x) (y₀:R y=b+c*y)
    (s₀:(b+c*y)*u-(a+c*x)*v=
      R w-4*c*w-((a+c*x)*(e+r*y)-(b+c*y)*(d+r*x)))
    (v₀:R x*R v-R y*R u=φ) (w₀:R (R w)=c*R w+φ):
    φ-2*c*R w+2*c*c*w=0:=by
  have g:=congrArg R.fn s₀
  simp only [R.add,R.sub,R.mul,fa,fb,fc,fd,fe,ff,R.four,x₀,y₀,w₀] at g
  have j:=notTwo ch
  apply mul_cancel_left j
  rw [x₀,y₀] at v₀
  grind


theorem Sky.compatibility (h:Sky F D g s t) (k:Fiber F (g i₁) s z P)
    (m:Grid F (g i₁) s t X Z) (e:Curve (g i₁) s X Z)
    (d:Beam F (g i₁) s a b c H) (f:Flash (g i₁) s a b c X Z)
    (r:Map2 F (g i₁).x (g i₁).y Y₁ Y₂):
    hess Y₁ Y₂ ((g i₁).shade a b c) (a+c*(g i₁).x) (b+c*(g i₁).y)-
      2*c*((a+c*(g i₁).x)*Y₁ ((g i₁).shade a b c)+(b+c*(g i₁).y)*Y₂ ((g i₁).shade a b c))+
      2*c*c*(g i₁).shade a b c=0:=by
  obtain ⟨x,y,l,o⟩:=h.live i₁
  obtain ⟨q,u,v⟩:=d.bearing h.stable x y
  obtain ⟨uu,vv,j⟩:=h.adjoint k m e d f
  have w:=d.shadow k
  have b₀:=h.polDir _ r m uu vv w j q
  have x₂:(H.bracket D) ((H.bracket D) (g i₁).x)=c*((H.bracket D) (g i₁).x):=by
    rw [u,Pen.add,Pen.mul,q d.wa,q d.wc];grind
  have y₂:(H.bracket D) ((H.bracket D) (g i₁).y)=c*((H.bracket D) (g i₁).y):=by
    rw [v,Pen.add,Pen.mul,q d.wb,q d.wc];grind
  have g₀:=(H.bracket D).final_spin h.ch (q d.wa) (q d.wb) (q d.wc)
    (q (h.stable d.wa)) (q (h.stable d.wb)) (q (h.stable d.wc)) u v
    (d.spin h.stable x y l o) b₀ (r.second_app q w x₂ y₂)
  rw [r.expand q w,u,v] at g₀
  exact g₀

end
end Array101.Swift

#print axioms Array101.Swift.Sky.compatibility