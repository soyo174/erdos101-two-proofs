import SwiftRank101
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


def Pen.times (P:Pen K) (a:K):Pen K where
  fn x:=a*P x
  sub x y:=by rw [P.sub];grind
  mul x y:=by rw [P.mul];grind

theorem Pen.quiet.times (h:P.quiet F) (a:K):(P.times a).quiet F:=by
  intro i k;change a*P i=0;rw [h k];grind

def Mark.vel (p:Mark K) (s:K):K:=p.v-s*p.u
def Mark.acc (p:Mark K) (s:K):K:=p.m-s*p.l

abbrev Stage (F:K→Prop) (p:Mark K) (s t:K):K→Prop:=Arena (Gen F [s,t]) [p.x,p.vel s]

structure Fiber (F:K→Prop) (p:Mark K) (s z:K) (P:Pen K) extends Pivot F p z where
  fix:P.quiet F
  ax:P p.x=0
  ay:P p.y=0
  az:P z=1
  rest:P.stable (Own F p)
  run:P p.v-s*P p.u≠0

theorem Sky.fiber (h:Sky F D g s t) (i:Role) (a:High F (g i)):
    ∃z:K,∃Z:Pen K,Fiber F (g i) s z Z:=by
  obtain ⟨z,v⟩:=h.pivot i a
  obtain ⟨Z,b,c,d⟩:=move_in h.ch h.base (p:=g i) (by simp [data]) v.mem v.free
  refine ⟨z,Z,v,b.nest (Gen.sub _ _),b (Gen.has _ (by simp)),b (Gen.has _ (by simp)),d,c,?_⟩
  intro e
  have l:=h.independent i (a:=Z (g i).u) (b:=Z (g i).v)
    (Know.sub _ (c (Gen.has _ (by simp [data])))) (Know.sub _ (c (Gen.has _ (by simp [data]))))
    (by grind)
  have r:=v.side
  grind

theorem Fiber.scale (k:Fiber F p s z P) (f:Q.quiet F)
    (a:Q p.x=0) (b:Q p.y=0) (m:Clan F p w):Q w=Q z*P w:=by
  have r:Q.minus P (Q z) |>.quiet (Gen F [p.x,p.y,z]):=by
    apply (f.sub k.fix (Q z)).gen
    intro i e
    change Q i-Q z*P i=0
    simp at e
    grind [k.ax,k.ay,k.az]
  have v:Q w-Q z*P w=0:= (r.hull.nest k.control).hull m
  grind

theorem Fiber.velocity (k:Fiber F p s z P) (f:Q.quiet F)
    (a:Q p.x=0) (b:Q p.y=0) (c:Q p.v=s*Q p.u):Q.quiet (Own F p):=by
  have d:=k.scale f a b (Clan.has F (show p.u∈data p by simp [data]))
  have e:=k.scale f a b (Clan.has F (show p.v∈data p by simp [data]))
  have u:=k.run
  have wz:Q z=0:=by grind
  intro i h
  rw [k.scale f a b (Know.sub _ h),wz];grind

theorem Fiber.stage (k:Fiber F p s z P) (a:p.y=s*p.x+t):
    Below (Clan F p) (Stage F p s t):=by
  apply Know.into
  intro i u Q f
  have m:=f.nest (Gen.sub _ _)
  have b:=f (Gen.has _ (show p.x∈[p.x,p.vel s] by simp))
  have c:=f (Gen.has _ (show p.vel s∈[p.x,p.vel s] by simp))
  have d:=m (Gen.has _ (show s∈[s,t] by simp))
  have e:=m (Gen.has _ (show t∈[s,t] by simp))
  have j:=Q.along a
  rw [Mark.vel,Q.sub,Q.mul] at c
  exact k.velocity (m.nest (Gen.sub _ _)) b (by grind) (by grind) u

theorem Fiber.land (k:Fiber F p s z P) (m:Clan F p w) (e:P w=0):Land F p w:=by
  intro Q f
  rw [k.scale (f.nest (Gen.sub _ _)) (f (Gen.has _ (by simp))) (f (Gen.has _ (by simp))) m,e]
  grind

theorem Pen.quiet.stage (n:P.quiet (Own F p)) (a:P s=0) (b:P t=0):P.quiet (Stage F p s t):=by
  obtain ⟨x,_,u,v,_⟩:=n.at_mark
  apply Pen.quiet.hull
  apply ((n.nest (Gen.sub _ _)).gen (l:=[s,t]) (by simp [a,b])).gen
  have e:P (p.vel s)=0:=by rw [Mark.vel,P.sub,P.mul,a,u,v];grind
  simp [x,e]

end
end Array101.Swift

#print axioms Array101.Swift.Fiber.stage