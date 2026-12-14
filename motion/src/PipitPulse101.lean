import PipitHot101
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


theorem Board.germs (h:Board D F X Y n s t) (d:i≠j)
    (n₀:1≤n) (a:Rise D F (X i) (Y i) 1) (b:Rise D F (X j) (Y j) 1)
    (f:Free F [s,t,X i,X j,X o]) (no:¬Free F [s,t,D s,D t,X i,X j,X o]):
    Know (Gen F [s,t,X i,X j,D s,D t]) (X o):=by
  have r:=h.six d n₀ a b (split_rank (l:=[s,t,X i,X j]) (r:=[X o]) h.base f).1
  intro P p
  apply Classical.byContradiction
  intro u
  apply no
  apply rank_transport h.base (Wren.extend h.ch h.base r p u) (by simp)
  intro p v;apply Gen.has;simp at v ⊢;grind

theorem pair_independent (ch:Unramified K) (b:Base F) (f:Free F l)
    (a:P.quiet (Gen F l)) (m:Q.quiet (Gen F l))
    (p:P x≠0) (u:P x*z+P y=0) (v:Q x*z+Q y≠0):
    Free F (l++[x,y]):=by
  have e:=Wren.extend ch b f a p
  let L:Pen K:=(Q.times (P x)).minus P (Q x)
  have o:L.quiet (Gen F (l++[x])):=by
    have d:Below (Gen F (l++[x])) (Gen (Gen F l) [x]):=by
      apply Gen.into (Gen.base _ _) ((Gen.sub _ _).trans (Gen.sub _ _))
      intro i m
      rcases List.mem_append.mp m with r|r
      · exact Gen.sub _ _ (Gen.has _ r)
      exact Gen.has _ r
    apply Pen.quiet.nest _ d
    apply ((m.times _).sub a _).gen
    simp only [List.mem_singleton]
    intro i hi;subst i;simp only [Pen.minus,Pen.times];grind
  have z₁:L y≠0:=by simp only [L,Pen.minus,Pen.times];grind
  simpa using Wren.extend ch b e o z₁

theorem bracketValue (ch:Unramified K) (km:0<k)
    (p:P (D s)≠0) (u:P (D s)*x+P (D t)=0)
    (e:P (Q (D s)*x+Q (D t))=0-((k+1:Nat):K)*P (D s))
    (a:P x=0) (c:Q x=1):
    P.bracket Q (D s)*x+P.bracket Q (D t)≠0:=by
  have r:=congrArg Q.fn u
  rw [Q.add,Q.mul,c,Q.zero] at r
  rw [P.add,P.mul,a,Semiring.natCast_succ] at e
  have z:=ch k km
  simp only [Pen.bracket];grind

theorem Board.pulse_seven (h:Board D F X Y n s t) (q:2*k+1≤n) (kp:0<k)
    (d:i≠j) (d':i≠o) (d₀:j≠o)
    (a:Rise D F (X i) (Y i) 1) (b:Rise D F (X j) (Y j) 1) (c:Rise D F (X o) (Y o) 1)
    (wide:¬Low D F (X i) (Y i) k) (low:Low D F (X j) (Y j) k)
    (thin:Low D F (X o) (Y o) k) (f:Free F [s,t,X i,X j,X o]):
    Free F [s,t,D s,D t,X i,X j,X o]:=by
  apply Classical.byContradiction
  intro m
  have g:=h.germs d (by omega) a b f m
  have g':Know (Gen F [s,t,X i,X o,D s,D t]) (X j):=by
    apply h.germs d' (by omega) a c
    · apply rank_transport h.base f (by simp)
      intro i p;apply Gen.has;simp at p ⊢;grind
    intro e;apply m;apply rank_transport h.base e (by simp)
    intro i p;apply Gen.has;simp at p ⊢;grind
  have r:=h.heat (by omega:k+1≤n) c d' d₀ wide low g'
  obtain ⟨P,p,x,y,u,v,w,l,t'⟩:=h.freezeJets q d.symm thin r g
  obtain ⟨Q,p',x',y',u',v',w',e⟩:=h.pulse (by omega:k+1≤n) d thin wide g
  have h' :=bracketValue h.ch kp l t' (e P p x) u u'
  let S:=Gen F [s,t,X i,X j,X o]
  have m₁:P.quiet S:=(p.nest (Gen.sub _ _)).gen (by simp [x,y,u,v,w])
  have raw: (P.bracket Q).quiet S:=by
    apply ((p.nest (Gen.sub _ _)).com p').gen
    intro z k
    simp at k
    simp only [Pen.bracket]
    have z:=P.zero
    have z' :=Q.zero
    have one:=P.one
    grind
  have b₀:=pair_independent h.ch h.base f m₁ raw l t' h'
  apply m
  apply rank_transport h.base b₀ (by simp)
  intro i v;apply Gen.has;simp at v ⊢;grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.pulse_seven