import PipitStrip101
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


def Rail (F:K→Prop) (D:Pen K) (s t x:K) (P:Pen K):Prop:=
  P.quiet F ∧ P s=0 ∧ P t=0 ∧ P x=0 ∧ P (D s)*x+P (D t)=0

theorem Board.trim (h:Board D F X Y n s t) (l:k+1≤n) (d:i≠j)
    (c:Rail F D s t (X i) P):
    ∃Q:Pen K,Q.quiet (Gen F [s,t,X i,X j,D s,D t]) ∧
      (P.minus Q 1).quiet (Gen F (steps D (X i) (Y i) (k+2))):=by
  obtain ⟨p,a,b,e,r⟩:=c
  obtain ⟨Q,v,w⟩:=h.relay i j d P p
  obtain ⟨x,y,z,u⟩:=w 0 (by omega)
  obtain ⟨x',y',z',u'⟩:=w 1 (by omega)
  simp only [power] at x y z u x' y' z' u'
  have g:=P.along (h.col i)
  have t₁:=Q.freeze (h.col i) (h.col j) (h.diff _ _ d) (by grind) (by grind)
  have n₁ (m:Role):D (Y m)=s*D (X m)+D s*X m+ D t:=by rw [D.along (h.col m)];grind
  have a₀:=P.secondary (n₁ i)
  have a₁:=Q.secondary (n₁ i)
  have a₂:=Q.secondary (n₁ j)
  have g₀:=h.diff _ _ d
  have a₃:Q (D s)=0:=by grind
  have a₄:Q (D t)=0:=by grind
  refine ⟨Q,v.gen (by simp [t₁.1,t₁.2,x,e,z,a₃,a₄]),cover (p.sub v 1) ?_ ?_⟩
  · intro m f;change P _-1*Q _=0;rw [(w m (by omega)).1];grind
  intro m f;change P _-1*Q _=0;rw [(w m (by omega)).2.1];grind

structure Gauge (D:Pen K) (F:K→Prop) (s t x r:K) (k:Nat) :Prop where
  nz:r≠0
  member:Arena F [s,t,D s,D t,x] r
  vary:∀P:Pen K,Rail F D s t x P→P r=((k+1:Nat):K)*P (D s)*r*r

theorem Rain.gauge (m:Rain D F X Y s t b k i o)
    (h:Board D F X Y n s t) (l:k+1≤n) (d:i≠j) (d₀:j≠o)
    (s₀:Sight F D s t (X i) (X j) (X o)) (s₁:Sight F D s t (X j) (X o) (X i)):
    Gauge D F s t (X i) b⁻¹ k:=by
  obtain ⟨P,v⟩:=m.drop j d d₀
  have e:=v.proper s₁ (h.diff _ _ d)
  have f:=v.known s₁ s₀
  have r (Q:Pen K) (u:Rail F D s t (X i) Q):
      Q b=0-((k+1:Nat):K)*Q (D s):=by
    obtain ⟨Z,q,q'⟩:=h.trim l d u
    have z:Z s=0:=q (Gen.has _ (by simp))
    have z':Z (D s)=0:=q (Gen.has _ (by simp))
    have a:=m.law _ q' (by simp only [Pen.minus,z,u.2.1];grind)
    have c:=f _ q
    simp only [Pen.minus,c,z'] at a;grind
  refine ⟨?_,(Arena.base _ _).inv ?_ e,?_⟩
  · have eq:=Field.mul_inv_cancel e;grind
  · intro Q q
    have x:Q s=0:=q (Gen.has _ (by simp))
    have y:Q t=0:=q (Gen.has _ (by simp))
    have z:Q (X i)=0:=q (Gen.has _ (by simp))
    have a:Q (D s)=0:=q (Gen.has _ (by simp))
    have b:Q (D t)=0:=q (Gen.has _ (by simp))
    rw [r Q ⟨q.nest (Gen.sub _ _),x,y,z,by grind⟩,a];grind
  intro Q q
  rw [Q.kill_inv e,r Q q];grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Rain.gauge