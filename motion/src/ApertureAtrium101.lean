import ApertureSleet101
/- Peeling the last scalar axis of a multi-axis projective motion: rules for two partial derivatives. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Atrium
open Array101.Swift (Pen Map2 Know Arena directions)
open Array101.Pearl (xfield yfield)
variable {P Q L:Pen K} {a₀ b₀ u₀ v₀ x₀ y₀:K} {M:Motor K} {A:List (K×K×K)} {o:Bool}

structure Chart (S:K→Prop) (a b:K) (P Q:Pen K):Prop extends Map2 S a b P Q where
  ch:Unramified K
  base:Base S

def Stamps (T:K→Prop) (M:Motor K):Prop:= T M.p ∧ T M.q ∧ T M.a ∧ T M.b ∧
  T M.c ∧ T M.d ∧ T M.i ∧ T M.j

def Gloss (P Q:Pen K) (M:Motor K):Prop:=
  P M.p=0 ∧ P M.q=0 ∧ P M.b=0 ∧ Q M.b=0 ∧ P M.j=0 ∧ Q M.j=0 ∧
  P M.a=Q M.p ∧ P M.c=Q M.q ∧ Q M.a=P M.i ∧ Q M.c=0 ∧
  P M.d=0 ∧ Q M.d=P M.i ∧ Q M.i=0

namespace Chart
variable (c:Chart S a b P Q)

theorem constant (u:Arena S [a,b] x) (v:P x=0) (w:Q x=0)
    (c:Chart S a b P Q):Know S x:=by
  intro H r
  rw [c.toMap2.expand r u,v,w];grind

theorem square (j:Arena S [a,b] x) (k:Arena S [a,b] y)
    (f:P x=0) (g:Q y=0) (h:Q x=P y) (c:Chart S a b P Q):
    Know S (P y) ∧ Know S (x-(P y)*b) ∧ Know S (y-(P y)*a):=by
  have r:=Arena.base S [a,b]
  have i:=c.toMap2.first k
  have p:P (P y)=0:=by rw [←h,c.toMap2.comm j,f,Q.zero]
  have q:Q (P y)=0:=by rw [←c.toMap2.comm k,g,P.zero]
  refine ⟨c.constant i p q,c.constant (r.sub j (r.mul i (Arena.has _ (by simp)))) ?_ ?_,
    c.constant (r.sub k (r.mul i (Arena.has _ (by simp)))) ?_ ?_⟩
  · rw [P.sub,P.mul,c.xy,p,f];grind
  · rw [Q.sub,Q.mul,c.yy,q,h];grind
  · rw [P.sub,P.mul,c.xx,p];grind
  · rw [Q.sub,Q.mul,c.yx,q,g];grind

theorem slant (j:Arena S [a,b] x) (k:Arena S [a,b] y)
    (f:P x=0) (g:P y=Q x) (t:Know S (Q y)) (c:Chart S a b P Q):
    Know S (P y) ∧ Know S (x-(P y)*b) ∧ Know S (y-(P y)*a-(Q y)*b):=by
  have r:=Arena.base S [a,b]
  have i:=c.toMap2.first k
  have z:=c.toMap2.second k
  have p:P (P y)=0:=by rw [g,c.toMap2.comm j,f,Q.zero]
  have q:Q (P y)=0:=by rw [←c.toMap2.comm k,t _ c.fst]
  refine ⟨c.constant i p q,c.constant (r.sub j (r.mul i (Arena.has _ (by simp)))) ?_ ?_,
    c.constant (r.sub (r.sub k (r.mul i (Arena.has _ (by simp))))
      (r.mul z (Arena.has _ (by simp)))) ?_ ?_⟩
  · rw [P.sub,P.mul,c.xy,p,f];grind
  · rw [Q.sub,Q.mul,c.yy,q,g];grind
  · rw [P.sub,P.sub,P.mul,P.mul,p,c.xx,c.xy,t _ c.fst];grind
  · rw [Q.sub,Q.sub,Q.mul,Q.mul,q,c.yx,c.yy,t _ c.snd];grind

theorem descend (z:Stamps (Arena S [a,b]) M) (g:Gloss P Q M) (c:Chart S a b P Q):
    ∃N:Motor K,Stamps (Know S) N ∧ ∃α β γ:K,Know S α ∧ Know S β ∧ Know S γ ∧
      ∀x y:K, M.X x y=N.X x y+(α+γ*x)*(a*x+b) ∧
        M.Y x y=N.Y x y+(β+γ*y)*(a*x+b):=by
  obtain ⟨p,q,r,t,u,v,i,j⟩:=z
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩:=g
  obtain ⟨γ,d₀,i₀⟩:=c.square v i h₁₁ h₁₃ h₁₂
  obtain ⟨β,q₀,c₀⟩:=c.square q u h₂ h₁₀ h₈.symm
  obtain ⟨α,p₀,a₀⟩:=c.slant p r h₁ h₇ (h₉.symm ▸ γ)
  rw [h₉] at a₀
  refine ⟨⟨_,_,_,M.b,_,_,_,M.j⟩,⟨p₀,q₀,a₀,c.constant t h₃ h₄,c₀,d₀,i₀,
    c.constant j h₅ h₆⟩,_,_,_,α,β,γ,?_⟩
  intro x y
  simp only [Motor.X,Motor.Y,xfield,yfield]
  grind only

end Chart
end Atrium
end
end Aperture101.Motion
