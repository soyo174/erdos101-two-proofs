import SwiftPen101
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

def Know (F:K→Prop) (x:K):Prop:=∀P:Pen K,P.quiet F→P x=0

theorem Know.base (F:K→Prop):Base (Know F):=by
  refine ⟨fun P _=>P.zero,fun P _=>P.one,?_,?_,?_⟩
  · intro i j a b P q;rw [P.sub,a P q,b P q];grind
  · intro i j a b P q;rw [P.mul,a P q,b P q];grind
  intro i a n P q
  have h:=P.mul i i⁻¹
  rw [Field.mul_inv_cancel n,P.one,a P q] at h
  grind

theorem Know.sub (F:K→Prop):Below F (Know F):=fun _ x _ r=>r x

theorem Know.into (a:Below S (Know T)):Below (Know S) (Know T):=by
  intro i h P q
  exact h P (fun _ e=>a e P q)

theorem Know.lift (h:Know F x) (a:Below F T):Know T x:=fun P n=>h P (n.nest a)

theorem Know.of_dep (ch:Unramified K) (b:Base F) (h:Dep F x):Know F x:=
  fun _ n=>n.dep ch b h

theorem Pen.kill (P:Pen K) (F:K→Prop):P.quiet F → P.quiet (Know F):=fun m _ t=>t P m

theorem Pen.quiet.hull (m:P.quiet F):P.quiet (Know F):=P.kill F m

theorem Pen.quiet.eq (a:P.quiet F) (b:Q.quiet F):P.matching Q F:=by
  intro i h;rw [a h,b h]

theorem Pen.matching.hull (a:P.matching Q F):P.matching Q (Know F):=by
  have m:(P.minus Q 1).quiet F:=by
    intro i h;change P i-1*Q i=0;rw [a h];grind
  intro i h
  have j:P i-1*Q i=0:=m.hull h
  grind

def Pen.preserve (P:Pen K) (F:K→Prop):Prop:=∀⦃x⦄,F x→Know F (P x)

theorem Pen.preserve.hull (a:P.preserve F):P.stable (Know F):=by
  intro i h Q b
  have g:(Q.bracket P).quiet F:=by
    intro j j₀
    change Q (P j)-P (Q j)=0
    rw [a j₀ Q b,b j₀,P.zero];grind
  have m:Q (P i)-P (Q i)=0:=h _ g
  rw [h _ b,P.zero] at m
  grind

theorem Pen.stable.pre (a:P.stable F):P.preserve F:=fun _ e=>Know.sub F (a e)

theorem Pen.stable.small (P:Pen K) (b:Base F):
    Base (fun i=>F i∧F (P i)):=by
  refine ⟨⟨b.zero,by rw [P.zero];exact b.zero⟩,⟨b.one,by rw [P.one];exact b.zero⟩,?_,?_,?_⟩
  · intro i j a c;exact ⟨b.sub a.1 c.1,by rw [P.sub];exact b.sub a.2 c.2⟩
  · intro i j a c;exact ⟨b.mul a.1 c.1,by rw [P.mul];exact b.add (b.mul a.2 c.1) (b.mul a.1 c.2)⟩
  intro i a n
  have ii:=b.inv a.1 n
  refine ⟨ii,?_⟩
  have h:=P.mul i i⁻¹
  rw [Field.mul_inv_cancel n,P.one] at h
  have g:P i⁻¹=i⁻¹*(0-P i*i⁻¹):=by
    have j:i*P i⁻¹=0-P i*i⁻¹:=by grind
    rw [←j,←Semiring.mul_assoc,Field.inv_mul_cancel n,Semiring.one_mul]
  rw [g]
  exact b.mul ii (b.sub b.zero (b.mul a.2 ii))

theorem Pen.into (b:Base T) (q:Below F T)
    (h:∀i,F i→T (P i)) (x:∀i∈l,T i) (y:∀i∈l,T (P i)):
    ∀⦃i⦄,Gen F l i→T (P i):=by
  have z:Below (Gen F l) (fun i=>T i∧T (P i)):=Gen.into
    (Pen.stable.small P b) (fun _ e=>⟨q e,h _ e⟩) (fun _ e=>⟨x _ e,y _ e⟩)
  exact fun _ m=>(z m).2

def Arena (F:K→Prop) (l:List K):K→Prop:=Know (Gen F l)

theorem Arena.base (F:K→Prop) (l:List K):Base (Arena F l):=Know.base _
theorem Arena.has (F:K→Prop) (a:x∈l):Arena F l x:=Know.sub _ (Gen.has _ a)
theorem Arena.sub (F:K→Prop) (l:List K):Below F (Arena F l):=(Gen.sub _ _).trans (Know.sub _)

theorem Arena.test (h:Arena F l x) (a:P.quiet F) (b:∀i∈l,P i=0):P x=0:=h P (a.gen b)
theorem Arena.absorb (q:Below F (Know T)) (j:∀i∈l,Know T i):Below (Arena F l) (Know T):=
  Know.into (Gen.into (Know.base _) q j)

theorem Pen.carry (q:∀i,F i→Arena F l (P i)) (w:∀i∈l,Arena F l (P i)):P.stable (Arena F l):=by
  have h:P.preserve (Gen F l):=Pen.into (Arena.base _ _) (Arena.sub _ _) q
    (fun _ e=>Arena.has _ e) w
  exact h.hull
end
end Array101.Swift
