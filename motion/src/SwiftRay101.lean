import SwiftAim101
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


theorem Fiber.restore (k:Fiber F p s z P) (a:Grid F p s t X Z)
    (l:p.y=s*p.x+t) (u:z=p.u) (h:Curve p s X Z):
    Land F p (P p.v) ∧ 2*X (P p.v)*X (P p.v)=(P p.v-s)*X (X (P p.v)):=by
  obtain ⟨_,r,_,i⟩:=a.flow l
  have t₁:=a.yy
  have t₂:=k.scale r a.yx i (Clan.has F (show p.v∈data p by simp [data]))
  have st:=a.tied.2.2.1
  rw [Mark.vel,Z.sub,Z.mul,st] at t₁
  rw [u] at t₂
  have e:Z p.u*(P p.v-s)=1:=by grind
  have d:=congrArg Z.fn e
  rw [Z.mul,h.flat,Z.sub,st,Z.one] at d
  have m:=k.scale r a.yx i (Know.sub _ (k.rest (Gen.has _ (show p.v∈data p by simp [data]))))
  rw [u] at m
  have j:P (P p.v)=0:=by grind
  have f:=X.inverse_curve e h.mixed
  rw [X.sub,a.tied.1,X.sub,X.zero] at f
  exact ⟨k.land (Know.sub _ (k.rest (Gen.has _ (by simp [data])))) j,by grind⟩

theorem Sky.project (h:Sky F D g s t) (i:Role) (m:Map2 F (g i).x (g i).y P Q)
    (a:Grid F (g i) s t X Z)
    (c:Land F (g i) w) (e:2*X w*X w=(w-s)*X (X w)):
    ∃a b c:K,F a ∧ F b ∧ F c ∧ a+c*(g i).x≠0 ∧ (a+c*(g i).x)*w=b+c*(g i).y:=by
  obtain ⟨H,b,r⟩:=h.shift i
  obtain ⟨xf,_,xy,_⟩:=a.flow (h.col i)
  rw [m.glide xf a.xx xy a.tied.1 c,m.sight xf a.xx xy c] at e
  obtain ⟨u,v⟩:=axis_poly H h.ch r (b c) (b (m.first c)) (b (m.second c))
    (b (m.first (m.first c))) (b (m.first (m.second c))) (b (m.second (m.second c))) e
  by_cases n:Q w=0
  · exact ⟨1,w,0,h.base.one,m.constant h.ch h.base h.tight c (by grind) n,
      h.base.zero,by grind,by grind⟩
  have f:=Arena.base F [(g i).x,(g i).y]
  have j:=f.inv (m.second c) n
  have d:=congrArg Q.fn v
  rw [Q.add,Q.mul,u,Q.zero,←m.comm c] at d
  have t₁:P (Q w)=(0-Q w)*Q w:=by grind
  have inv:=(Field.mul_inv_cancel n)
  have px:P ((Q w)⁻¹)=1:=by rw [P.kill_inv n,t₁];grind
  have py:Q ((Q w)⁻¹)=0:=by rw [Q.kill_inv n,u];grind
  refine ⟨(Q w)⁻¹-(g i).x,w*(Q w)⁻¹-(g i).y,1,?_,?_,h.base.one,by grind,by grind⟩
  · exact m.constant h.ch h.base h.tight (f.sub j (Arena.has _ (by simp)))
      (by rw [P.sub,px,m.xx];grind) (by rw [Q.sub,py,m.yx];grind)
  exact m.constant h.ch h.base h.tight (f.sub (f.mul c j) (Arena.has _ (by simp)))
    (by rw [P.sub,P.mul,px,m.xy];grind) (by rw [Q.sub,Q.mul,py,m.yy];grind)

structure Beam (F:K→Prop) (p:Mark K) (s a b c:K) (P:Pen K):Prop where
  wa:F a
  wb:F b
  wc:F c
  fix:P.quiet F
  ax:P p.x=0
  ay:P p.y=0
  du:P p.u=a+c*p.x
  dv:P p.v=b+c*p.y
  gold:P.stable (Clan F p)
  run:b+c*p.y-s*(a+c*p.x)≠0

theorem Sky.beam (h:Sky F D g s t) (k:Fiber F (g i₁) s z P)
    (a:Grid F (g i₁) s t X Z) (e:Curve (g i₁) s X Z):
    ∃a b c:K,∃R:Pen K,Beam F (g i₁) s a b c R:=by
  rcases k.side with u|⟨u,v⟩
  · obtain ⟨A,B,w⟩:=h.map2 i₁
    obtain ⟨j,o⟩:=k.restore a (h.col _) u e
    obtain ⟨l,r,c,hl,hr,hc,n,f⟩:=h.project _ w a j o
    let β:=l+c*(g i₁).x
    have b:=Clan.base F (g i₁)
    have t:Clan F (g i₁) β:=b.add (Clan.sub _ _ hl) (b.mul (Clan.sub _ _ hc)
      (Clan.has _ (by simp [data])))
    refine ⟨l,r,c,P.times β,hl,hr,hc,k.fix.times _,?_,?_,?_,f,?_,?_⟩
    · change β*P (g i₁).x=0;rw [k.ax];grind
    · change β*P (g i₁).y=0;rw [k.ay];grind
    · change β*P (g i₁).u=β;rw [←u,k.az];grind
    · exact fun _ i=>b.mul t (k.rest.pre.hull i)
    have p:=k.run
    rw [←u,k.az] at p
    grind
  have v₀:=v.test k.fix (by simp [k.ax,k.ay])
  refine ⟨0,1,0,P,h.base.zero,h.base.one,h.base.zero,k.fix,k.ax,k.ay,by grind,
    ?_,k.rest.pre.hull,by grind⟩
  rw [←u,k.az];grind


theorem Beam.nonzero (d:Beam F p s a b c H):a≠0∨b≠0∨c≠0:=by have e:=d.run; grind

theorem Beam.land (d:Beam F p s a b c H) (k:Fiber F p s z P)
    (u:Clan F p w) (e:H w=0):Land F p w:=by
  have n:H z≠0:=by
    intro r
    have f:=k.scale d.fix d.ax d.ay (Clan.has F (show p.u∈data p by simp [data]))
    have g:=k.scale d.fix d.ax d.ay (Clan.has F (show p.v∈data p by simp [data]))
    have j:=d.run
    rw [d.du,r] at f
    rw [d.dv,r] at g
    grind
  have f:=k.scale d.fix d.ax d.ay u
  exact k.land u (by grind)

theorem Beam.align (d:Beam F p s a b c H) (k:Fiber F p s z P)
    (l:p.y=s*p.x+t) (m:Grid F p s t X Z) (u:Clan F p w):
    H w=(b+c*p.y-s*(a+c*p.x))*Z w:=by
  obtain ⟨_,r,_,zy⟩:=m.flow l
  have j:=m.yy
  rw [Mark.vel,Z.sub,Z.mul,m.tied.2.2.1] at j
  let n:=b+c*p.y-s*(a+c*p.x)
  have f:((H.minus Z n).quiet (Own F p)):=by
    apply k.velocity (d.fix.sub r _)
    · simp only [Pen.minus,d.ax,m.yx];grind
    · simp only [Pen.minus,d.ay,zy];grind
    simp only [Pen.minus,d.du,d.dv,n];grind
  have e:H w-n*Z w=0:=f.hull u
  exact show H w=n*Z w by grind

end
end Array101.Swift

#print axioms Array101.Swift.Beam.align