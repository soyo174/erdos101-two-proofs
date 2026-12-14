import ApertureHarrow101
/- Two anchoring directions on each of three generic points force a single algebraic projective velocity. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Glint Meridian
open Sundial (Unary)
variable {F:ChartCoef K} {P:Nat→Nat→K} {g:K→K} {h:Nat→K→K}
  {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ z₁ z₂ w₁ w₂ c₁ c₂ d₁ d₂:K}

variable {P Q H:Target K}

def Anchor (S T:K→Prop) (n:Nat) (F:ChartCoef K) (P Q:Target K):Prop:=
  Known T Q ∧ Free S [Q.x,Q.y] ∧ ∃a:K,Shot n F P Q a

def Twin (S T:K→Prop) (n:Nat) (F:ChartCoef K) (P:Target K):Prop:=
  ∃Q H:Target K,Q.x≠H.x ∧ Anchor S T n F P Q ∧ Anchor S T n F P H

theorem Twin.velocity (ch:Unramified K) (s:Base S) (t:Base T) (l:Below S T)
    (f:Active S n F) (p:Free T [P.x,P.y]) (r:Twin S T n F P):
    Dep (Gen T [P.x,P.y]) P.u ∧ Dep (Gen T [P.x,P.y]) P.v:=by
  obtain ⟨q,h,ne,⟨k₁,p₁,z₁,g₁⟩,k₂,p₂,z₂,g₂⟩:=r
  obtain ⟨s₁,d₁,a₁⟩:=g₁.normal ch s t l f p p₁ k₁
  obtain ⟨s₂,_,a₂⟩:=g₂.normal ch s t l f p p₂ k₂
  have different:z₁≠z₂:=by
    intro u
    subst z₂
    obtain ⟨b,_,_,p₀,p₁,_⟩:=g₁.sight
    obtain ⟨d,_,_,h₀,h₁,_⟩:=g₂.sight
    exact d₁ (Base.solve (z:=z₁) (w:=b) t k₁.1 k₂.1 ne k₁.2.1 k₂.2.1
      (by grind) (by grind)).1
  have B:=Gen.base T [P.x,P.y]
  have Z:=algebraic B
  have z₁':=Z.sub Z.zero ((FiniteOver.self _).dep B B s₁)
  have z₂':=Z.sub Z.zero ((FiniteOver.self _).dep B B s₂)
  exact Base.solve Z z₁' z₂' (by grind) a₁ a₂ (by grind) (by grind)

def Pinned (M:Motor K) (P:Target K):Prop:=
  P.u=M.X P.x P.y ∧ P.v=M.Y P.x P.y

def Glimpse (T:K→Prop) (P Q H:Target K) (a b c d:K):Prop:=
  Free T [b,a,P.x,Q.x,H.x] ∧ P.y=a*P.x+b ∧ Q.y=a*Q.x+b ∧ H.y=a*H.x+b ∧
  P.v-a*P.u=c*P.x+d ∧ Q.v-a*Q.u=c*Q.x+d ∧ H.v-a*H.u=c*H.x+d

theorem Twin.travel (ch:Unramified K) (s:Base S) (t:Base T) (l:Below S T)
    (f:Active S n F) (r:Twin S T n F P) (g:P.y=a*P.x+b):
    traveling T a b P.x P.u P.v:=by
  unfold traveling
  rw [←g]
  exact fun p=>r.velocity ch s t l f p

theorem force_field (ch:Unramified K) (s:Base S) (t:Base T) (l:Below S T)
    (f:Active S n F) (p:Twin S T n F P) (q:Twin S T n F Q) (h:Twin S T n F H)
    (g:Glimpse T P Q H a b c d):
    ∃M:Motor K,(∀i∈M.script8,Dep T i) ∧ Pinned M P ∧ Pinned M Q ∧ Pinned M H:=by
  obtain ⟨r,x,y,z,i,j,k⟩:=g
  obtain ⟨p₀,q₀,a₀,b₀,c₀,d₀,u₀,v₀,e,g₁,g₂,g₃⟩:=projected_triple ch t r
    (p.travel ch s t l f x) (q.travel ch s t l f y) (h.travel ch s t l f z) i j k
  exact ⟨⟨p₀,q₀,a₀,b₀,c₀,d₀,u₀,v₀⟩,e,
    by unfold Pinned;rw [x];exact g₁,by unfold Pinned;rw [y];exact g₂,
    by unfold Pinned;rw [z];exact g₃⟩

end Ridge
end
end Aperture101.Motion
