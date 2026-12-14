import PipitThin101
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


structure Calm (D:Pen K) (F:K→Prop) (X Y:Role→K) (n:Nat) (s t:K)
    : Prop extends Board D F X Y n s t where
  nn:1≤n
  start:∀i,Rise D F (X i) (Y i) 1
  five:∀i j o:Role,i≠j→i≠o→j≠o→Free F [s,t,X i,X j,X o]
  small:∀i j o:Role,¬Free F [s,t,D s,D t,X i,X j,X o]

theorem Calm.sees (h:Calm D F X Y n s t) (i j o:Role) (d:i≠j) (e:i≠o) (f:j≠o):
    Sight F D s t (X i) (X j) (X o):=
  h.toBoard.germs d h.nn (h.start _) (h.start _) (h.five _ _ _ d e f) (h.small _ _ _)

theorem Calm.six (h:Calm D F X Y n s t) (d:i≠j):Free F [s,t,D s,D t,X i,X j]:=by
  obtain ⟨o,e,f⟩:=spare i j
  have a:Free F [s,t,X i,X j]:=
    (split_rank (l:=[s,t,X i,X j]) (r:=[X o]) h.base (h.five _ _ _ d e f)).1
  have b:=h.toBoard.six d h.nn (h.start _) (h.start _) a
  apply rank_transport h.base b (by simp)
  intro i m;apply Gen.has;simp at m ⊢;grind

theorem Calm.locked (h:Calm D F X Y n s t) (v:2*(k+1)≤n) (kp:2≤k)
    (d:i≠j) (e:i≠o) (f:j≠o)
    (wi:¬Low D F (X i) (Y i) k) (wj:¬Low D F (X j) (Y j) k)
    (thin:Low D F (X o) (Y o) k):
    Dep F (cross X):=by
  have b:=h.toBoard
  have a:Free F [s,t,X i,X j]:=
    (split_rank (l:=[s,t,X i,X j]) (r:=[X o]) h.base (h.five _ _ _ d e f)).1
  have z:D (cross X)=0:=by
    apply Classical.byContradiction
    intro g
    exact h.small o i j (seven h.ch h.base h.relay h.col h.diff g h.pos h.stable
      v e.symm f.symm d thin (h.five _ _ _ e.symm f.symm d))
  exact b.fixed (by omega) d a
    (b.first_pair (by omega) wi (by omega)) (b.first_pair (by omega) wj (by omega))
    (b.raised (by omega) wi kp) (b.raised (by omega) wj kp) (h.small _ _) z

theorem Calm.contrast (h:Calm D F X Y n s t) (v:k+1≤n) (kp:0<k)
    (d:i≠j) (e:i≠o) (f:j≠o)
    (wi:¬Low D F (X i) (Y i) k) (wj:¬Low D F (X j) (Y j) k)
    (thin:Low D F (X o) (Y o) k) (c:Dep F (cross X)):False:=by
  have a:=h.toBoard.twin v kp d e f wi wj thin h.sees c
  exact remove_last (l:=[s,t,D s,D t,X i]) h.base (h.six e) (a.dep h.ch (Gen.base _ _))

/-- With singleton velocity rank growth and no rank-seven triple, all four
labels first lose double rank growth simultaneously (except at order one). -/
theorem Calm.synchronised (h:Calm D F X Y n s t) (v:2*(k+1)≤n) (kp:2≤k)
    (i o:Role):Low D F (X i) (Y i) k↔Low D F (X o) (Y o) k:=by
  suffices g:∀i o:Role,Low D F (X o) (Y o) k→Low D F (X i) (Y i) k from
     ⟨g o i,g i o⟩
  intro i o r
  apply Classical.byContradiction
  intro w
  have e:i≠o:=by intro a;subst i;exact w r
  obtain ⟨j,d,f⟩:=spare i o
  by_cases b:Low D F (X j) (Y j) k
  · exact h.small i j o (h.toBoard.pulse_seven (by omega:2*k+1≤n) (by omega) d e f.symm
      (h.start _) (h.start _) (h.start _) w b r (h.five _ _ _ d e f.symm))
  exact h.contrast (by omega:k+1≤n) (by omega) d e f.symm w b r (h.locked v kp d e f.symm w b r)

end
end Array101.Pipit
#print axioms Array101.Pipit.Calm.synchronised