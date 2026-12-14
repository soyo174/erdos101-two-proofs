import SwiftRay101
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


def Mark.shade (p:Mark K) (a b c:K):K:=(b+c*p.y)*p.u-(a+c*p.x)*p.v
def Mark.light (p:Mark K) (s a b c:K):K:=b+c*p.y-s*(a+c*p.x)

theorem Mark.split (p:Mark K) (s a b c:K):
    p.shade a b c=p.light s a b c*p.u-(a+c*p.x)*p.vel s:=by
  unfold Mark.light Mark.shade Mark.vel
  grind

theorem Beam.shadow (d:Beam F p s a b c H) (k:Fiber F p s z P):Land F p (p.shade a b c):=by
  apply d.land k
  · have f:=Clan.base F p
    have j:=Clan.sub F p
    exact f.sub (f.mul (f.add (j d.wb) (f.mul (j d.wc) (Clan.has _ (by simp [data]))))
      (Clan.has _ (by simp [data]))) (f.mul (f.add (j d.wa) (f.mul (j d.wc)
      (Clan.has _ (by simp [data])))) (Clan.has _ (by simp [data])))
  simp only [Mark.shade,H.sub,H.add,H.mul,d.fix d.wa,d.fix d.wb,d.fix d.wc,d.ax,d.ay,d.du,d.dv]
  grind

theorem Beam.rise (d:Beam F p s a b c H) (l:p.y=s*p.x+t) (m:Grid F p s t X Z):
    X (p.light s a b c)=0 ∧ Z (p.light s a b c)=0 ∧ X (a+c*p.x)=c:=by
  obtain ⟨f,j,y,h⟩:=m.flow l
  simp only [Mark.light,X.sub,X.add,X.mul,Z.sub,Z.add,Z.mul,f d.wa,f d.wb,f d.wc,
    j d.wa,j d.wb,j d.wc,m.xx,m.yx,y,h,m.tied.1,m.tied.2.2.1]
  grind

structure Flash (p:Mark K) (s a b c:K) (X Z:Pen K):Prop where
  first:X (p.shade a b c)=p.light s a b c*X p.u-c*p.vel s
  second:X (X (p.shade a b c))=p.light s a b c*X (X p.u)
  third:X (X (X (p.shade a b c)))=0
  flux:p.light s a b c*Z p.u=a+c*p.x
  slope:p.light s a b c*X (Z p.u)=c

theorem Beam.flash (d:Beam F p s a b c H) (k:Fiber F p s z P)
    (l:p.y=s*p.x+t) (m:Grid F p s t X Z) (e:Curve p s X Z):
    Flash p s a b c X Z:=by
  obtain ⟨f,_,a₀⟩:=d.rise l m
  have r:=d.align k l m (Clan.has F (show p.u∈data p by simp [data]))
  rw [d.du] at r
  have t:p.light s a b c*Z p.u=a+c*p.x:=r.symm
  have t₁:=congrArg X.fn t
  rw [X.mul,f,a₀] at t₁
  have i:X (p.shade a b c)=p.light s a b c*X p.u-c*p.vel s:=by
    rw [Mark.split p s,X.sub,X.mul,X.mul,a₀,f,m.xy]
    grind
  have j:=congrArg X.fn i
  rw [X.sub,X.mul,X.mul,f,m.xy,(m.flow l).1 d.wc] at j
  have j':X (X (p.shade a b c))=p.light s a b c*X (X p.u):=by grind
  have o:=congrArg X.fn j'
  rw [X.mul,f,e.third] at o
  exact ⟨i,j',by grind,t,by grind⟩

theorem Sky.reflect (h:Sky F D g s t) (k:Fiber F (g i₁) s z P)
    (a₀:Grid F (g i₁) s t X Z) (e:Curve (g i₁) s X Z)
    (m:Flash (g i₁) s a b c X Z) (j:Role):
    2*(g j).shade a b c=2*(g i₁).shade a b c+
      2*((g j).x-(g i₁).x)*X ((g i₁).shade a b c)+
      ((g j).x-(g i₁).x)*((g j).x-(g i₁).x)*X (X ((g i₁).shade a b c)):=by
  have u:(g j).light s a b c=(g i₁).light s a b c:=by
    rw [Mark.light,Mark.light,h.col i₁,h.col j];grind
  have r:=congrArg (fun x=>(g i₁).light s a b c*x) (h.spread k a₀ e j)
  rw [m.second,m.first,Mark.split _ s,Mark.split _ s,u]
  have f:=m.flux
  have o:=m.slope
  grind


def Pen.adj (H:Pen K) (x y c:K):K:=H x-4*c*y

theorem Beam.accel (d:Beam F p s a b c H) (k:Fiber F p s z P)
    (l:p.y=s*p.x+t) (m:Grid F p s t X Z):
    H.adj p.m p.v c-s*H.adj p.l p.u c=p.light s a b c*Z (p.acc s)-4*c*p.vel s:=by
  have i:=d.align k l m (Clan.has F (show p.m∈data p by simp [data]))
  have j:=d.align k l m (Clan.has F (show p.l∈data p by simp [data]))
  rw [Pen.adj,Pen.adj,Mark.light,Mark.acc,Mark.vel,Z.sub,Z.mul,m.tied.2.2.1,i,j]
  grind

theorem Pen.four (P:Pen K):P 4=0:=by rw [show (4:K)=2+2 by grind,P.add,P.two];grind

theorem Sky.adjoint (h:Sky F D g s t) (k:Fiber F (g i₁) s z P)
    (m:Grid F (g i₁) s t X Z) (e:Curve (g i₁) s X Z)
    (d:Beam F (g i₁) s a b c H) (f:Flash (g i₁) s a b c X Z):
    Land F (g i₁) (H.adj (g i₁).l (g i₁).u c) ∧ Land F (g i₁) (H.adj (g i₁).m (g i₁).v c) ∧
      X (H.adj (g i₁).m (g i₁).v c)-s*X (H.adj (g i₁).l (g i₁).u c)=
        X (X ((g i₁).shade a b c)):=by
  have v:=d.accel k (h.col _) m
  obtain ⟨i,j,_⟩:=d.rise (h.col _) m
  obtain ⟨x,y,_⟩:=m.flow (h.col _)
  obtain ⟨u,_,w,_⟩:=m.tied
  have base:=Clan.base F (g i₁)
  have four:Clan F (g i₁) 4:=by
    rw [show (4:K)=1+1+1+1 by grind]
    exact base.add (base.add (base.add base.one base.one) base.one) base.one
  have inc:∀l r:K,l∈data (g i₁)→r∈data (g i₁)→Clan F (g i₁) (H.adj l r c):=
    fun _ _ hl hr=>base.sub (d.gold (Clan.has _ hl))
      (base.mul (base.mul four (Clan.sub _ _ d.wc)) (Clan.has _ hr))
  have l₀:=inc (g i₁).l (g i₁).u (by simp [data]) (by simp [data])
  have m₀:=inc (g i₁).m (g i₁).v (by simp [data]) (by simp [data])
  have n:=congrArg Z.fn v
  have o:=congrArg X.fn v
  rw [Z.sub,Z.mul,Z.sub,Z.mul,Z.mul,Z.mul,Z.four,y d.wc,w,j,m.yy,e.zz] at n
  rw [X.sub,X.mul,X.sub,X.mul,X.mul,X.mul,X.four,x d.wc,u,i,m.xy,e.xz] at o
  have a₀:=f.slope
  have m₁:=d.align k (h.col _) m m₀
  have l₁:=d.align k (h.col _) m l₀
  have j₁:Z (H.adj (g i₁).m (g i₁).v c)=s*Z (H.adj (g i₁).l (g i₁).u c):=by grind
  obtain ⟨r₁,r₂⟩:=h.independent _ (d.gold l₀) (d.gold m₀) (by grind)
  exact ⟨d.land k l₀ r₁,d.land k m₀ r₂,by rw [f.second];grind⟩

end
end Array101.Swift

#print axioms Array101.Swift.Sky.adjoint