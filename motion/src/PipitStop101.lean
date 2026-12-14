import PipitFly101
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


theorem Board.finished (h:Board D F X Y n s t) (halt:¬Rise D F (X i) (Y i) k) (l:k≤m):
    ¬Rise D F (X i) (Y i) m:=by
  obtain ⟨v,a,b⟩:=h.freezes halt
  intro rise
  apply rise
  have e:=Gen.down (S:=F) (.self _) (inside l D (X i) (Y i))
  exact ⟨Know.dep h.ch (Gen.base _ _) ((iter_inside v a _).lift e),
    Know.dep h.ch (Gen.base _ _) ((iter_inside v b _).lift e)⟩

theorem Board.large (h:Board D F X Y n s t) (l:k≤n) (w:¬Low D F (X i) (Y i) k):
    Free F (steps D (X i) (Y i) (k+1)):=by
  induction k with
  | zero=>exact h.pos i
  | succ k ih=>exact advance h.base (ih (by omega) (h.down (by omega) w)) w

theorem Calm.afterAll (h:Calm D F X Y n s t) (q:2*k+1≤n)
    (thin:∀o,Low D F (X o) (Y o) k) (i:Role):
    ¬Rise D F (X i) (Y i) (k+1):=by
  obtain ⟨j,d,_⟩:=spare i i
  obtain ⟨o,a,b⟩:=spare i j
  exact h.after q d a b (thin _) (thin _)

theorem Calm.final (h:Calm D F X Y n s t) (q:2*(k+1)≤n)
    (kp:2≤k) (thin:Low D F (X o) (Y o) k) (i:Role):
    ¬Rise D F (X i) (Y i) (k+1):=
  h.afterAll (by omega:2*k+1≤n) (fun j=>(h.synchronised q kp j o).mpr thin) i

theorem Calm.parallel (h:Calm D F X Y n s t) (q:2*(k+1)≤n) (kp:2≤k)
    (grow:Rise D F (X i) (Y i) (k+1)) (o:Role):
    ¬Low D F (X o) (Y o) k ∧ Rise D F (X o) (Y o) (k+1):=
  h.wave (by omega:k+1≤n) (fun g=>h.final q kp g i grow) grow o

theorem Calm.sole (h:Calm D F X Y n s t) (q:5≤n)
    (low:Low D F (X o) (Y o) 1) (w:¬Low D F (X i) (Y i) 1):
    Rise D F (X o) (Y o) 2 ∧ ¬Dep F (cross X) ∧ ¬Rise D F (X o) (Y o) 3 ∧
      ∀j:Role,j≠o→¬Low D F (X j) (Y j) 1 ∧ ¬Rise D F (X j) (Y j) 2:=by
  have d:i≠o:=by intro e;subst o;exact w low
  have f (j:Role)(p:j≠o):¬Low D F (X j) (Y j) 1 ∧ ¬Rise D F (X j) (Y j) 2:=by
    have a:¬Low D F (X j) (Y j) 1:=by
      by_cases e:j=i
      · subst j;exact w
      intro b
      exact h.small i j o (h.toBoard.pulse_seven (by omega:2*1+1≤n) (by omega)
        (Ne.symm e) d p (h.start _) (h.start _) (h.start _) w b low (h.five _ _ _ (Ne.symm e) d p))
    exact ⟨a,fun r=>(h.wave (by omega:1+1≤n) a r o).1 low⟩
  obtain ⟨j,e,p⟩:=spare i o
  refine ⟨h.toBoard.heat (by omega:1+1≤n) (h.start _) e p w low (h.sees _ _ _ e d p.symm),
    fun g=>h.contrast (by omega:1+1≤n) (by omega) e d p.symm w (f _ p.symm).1 low g,?_,f⟩
  exact h.after (by omega:2*2+1≤n) d.symm p e (.inr (Classical.byContradiction (f i d).2).1)
    (.inr (Classical.byContradiction (f j p.symm).2).1)

end
end Array101.Pipit
#print axioms Array101.Pipit.Calm.sole