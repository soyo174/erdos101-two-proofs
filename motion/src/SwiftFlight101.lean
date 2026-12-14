import SwiftPilot101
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


theorem Sky.independent (h:Sky F D g s t) (i:Role)
    (u:Clan F (g i) a) (v:Clan F (g i) b) (e:b=s*a):a=0 ∧ b=0:=by
  obtain ⟨P,q,j⟩:=h.slope i
  have f:=P.mul s a
  rw [← e,q.hull v,q.hull u] at f
  grind

theorem Pen.freeze (P:Pen K)
    (e:y=s*x+t) (f:v=s*u+t) (d:x≠u) (a:P y=s*P x) (b:P v=s*P u):
    P s=0 ∧ P t=0:=by
  have m:=P.along e
  have n:=P.along f
  grind

theorem Sky.offset (h:Sky F D g s t) (n:i₂≠i₁) (k:High F (g i₂)):
    ∃P:Pen K,P.quiet (Own F (g i₁)) ∧ P s=0 ∧ P (D s)≠0:=by
  obtain ⟨Q,b,u,v,a,r⟩:=k.turn h.ch h.base
  obtain ⟨P,_,c,m⟩:=(h.sep _ _ n).relay h.ch h.base b
  obtain ⟨x₁,y₁,u₁,v₁,_⟩:=m.at_mark
  obtain ⟨x₂,y₂,u₂,v₂,_⟩:=c.at_mark
  have f:=P.freeze (h.col i₂) (h.col i₁) (h.diff _ _ n) (by grind) (by grind)
  refine ⟨P,m,f.1,?_⟩
  intro e
  have m₁:=P.secondary (h.jump i₁).1
  have m₂:=P.secondary (h.jump i₂).1
  have m₃:Q (g i₂).v=s*Q (g i₂).u:=by grind
  have zu:Clan F (g i₂) (Q (g i₂).u):=Know.sub _ (a (Gen.has F (by simp [data])))
  have zv:Clan F (g i₂) (Q (g i₂).v):=Know.sub _ (a (Gen.has F (by simp [data])))
  exact r.elim (fun z=>z (h.independent _ zu zv m₃).1) (fun z=>z (h.independent _ zu zv m₃).2)

theorem Pen.tertiary (P:Pen K) (a:P s=0) (b:P σ=0)
    (e:w=s*z+2*σ*u+ρ*x+η):
    P w=s*P z+2*σ*P u+P ρ*x+ρ*P x+P η:=by
  rw [e,P.add,P.add,P.add,P.mul,P.mul,P.mul,P.mul,P.two,a,b]
  grind

end
end Array101.Swift

#print axioms Array101.Swift.Sky.offset