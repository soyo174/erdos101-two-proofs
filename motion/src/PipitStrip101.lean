import PipitPulse101
namespace Array101.Pipit
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v : K}
  {l l' : List K}

open Aperture101.Motion.Pendulum
variable {P Q H D:Pen K} {X Y:Role→K} {m n k:Nat} {i j o:Role}


structure Pulse (F:K→Prop) (D:Pen K) (s t x y z b:K) (P:Pen K):Prop where
  fix:P.quiet F
  left:P s=0
  right:P t=0
  pivot:P x=1
  low:P y=0
  frozen:P z=0
  norm:P (D s)*x+P (D t)=b
  still:P (D s)*z+P (D t)=0

abbrev Sight (F:K→Prop) (D:Pen K) (s t x y z:K):Prop:=
  Arena F [s,t,x,y,D s,D t] z

theorem Pulse.nonzero (h:Pulse F D s t x y z b P) (j:Sight F D s t z y x):P (D s)≠0:=by
  intro g
  have q:=h.still
  have r:P (D t)=0:=by grind
  have p:=j.test h.fix (by simp [h.left,h.right,h.frozen,h.low,g,r])
  rw [h.pivot] at p
  grind

theorem Pulse.proper (h:Pulse F D s t x y z b P) (j:Sight F D s t z y x)
    (d:x≠z):b≠0:=by
  have g:=h.nonzero j
  have p:=h.norm
  have r:=h.still;grind

theorem Pulse.inert (h:Pulse F D s t x y z b P) (j:Sight F D s t z y x)
    (u:Q.quiet F) (l:Q s=0) (r:Q t=0) (xx:Q x=0) (yy:Q y=0) (zz:Q z=0)
    (p:Q (D s)*z+Q (D t)=0):
    Q (D s)=0 ∧ Q (D t)=0:=by
  have nq:=h.nonzero j
  have nt:=h.still
  let L:Pen K:=(Q.times (P (D s))).minus P (Q (D s))
  have m:L.quiet F:=(u.times _).sub h.fix _
  have a:=j.test m (by
    intro v w;simp at w
    simp only [L,Pen.minus,Pen.times]
    have g:=h.left
    have g':=h.right
    have e:=h.low
    have e':=h.frozen
    grind)
  simp only [L,Pen.minus,Pen.times,h.pivot,xx] at a
  grind

theorem Pulse.known (h:Pulse F D s t x y z b P) (j:Sight F D s t z y x)
    (i:Sight F D s t x z y):
    Arena F [s,t,x,z,D s,D t] b:=by
  intro R f
  have fix:=f.nest (Gen.sub _ _)
  have a:R s=0:=f (Gen.has _ (by simp))
  have u:R t=0:=f (Gen.has _ (by simp))
  have l:R x=0:=f (Gen.has _ (by simp))
  have m:R z=0:=f (Gen.has _ (by simp))
  have c:R y=0:=i R f
  have e:R (D s)=0:=f (Gen.has _ (by simp))
  have e':R (D t)=0:=f (Gen.has _ (by simp))
  have n:=congrArg R.fn h.still
  rw [R.add,R.mul,R.zero,m] at n
  have r:=h.inert j (fix.com h.fix)
    (by simp only [Pen.bracket,h.left,a,R.zero,P.zero];grind)
    (by simp only [Pen.bracket,h.right,u,R.zero,P.zero];grind)
    (by simp only [Pen.bracket,h.pivot,l,R.one,P.zero];grind)
    (by simp only [Pen.bracket,h.low,c,R.zero,P.zero];grind)
    (by simp only [Pen.bracket,h.frozen,m,R.zero,P.zero];grind)
    (by simp only [Pen.bracket,e,e',P.zero];grind)
  simp only [Pen.bracket,e,e',P.zero] at r
  rw [←h.norm,R.add,R.mul,l]
  grind

structure Rain (D:Pen K) (F:K→Prop) (X Y:Role→K) (s t b:K) (k:Nat) (i o:Role) :Prop where
  drop:∀j:Role,i≠j→j≠o→∃P:Pen K,Pulse F D s t (X i) (X o) (X j) b P
  law:∀P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) (k+2)))→P s=0→
        P b=0-((k+1:Nat):K)*P (D s)

theorem Board.rain (h:Board D F X Y n s t) (l:k+1≤n)
    (thin:Low D F (X o) (Y o) k) (wide:¬Low D F (X i) (Y i) k)
    (f:∀j:Role,i≠j→j≠o→Sight F D s t (X i) (X j) (X o)):
    ∃b:K,Rain D F X Y s t b k i o:=by
  obtain ⟨P,p,q,w,g⟩:=h.edgeJet wide
  refine ⟨_,⟨?_,g⟩⟩
  intro j d e
  obtain ⟨Q,z,r,v,m,n⟩:=h.drip l d p q w
  obtain ⟨⟨c,_⟩,_⟩:=h.water l thin (f _ d e) z
  obtain ⟨u,v'⟩:=z.frozen k (Nat.le_refl _)
  refine ⟨iter D Q k,calm z.fix h.stable _,u,v',r,c,v,?_,?_⟩
  · rw [shift u,shift v',m]
  rw [shift u,shift v',n]

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.rain