import PipitWash101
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


theorem Board.nonseven (h:Board D F X Y n s t)
    (f:Free F [s,t,X i,X j,D s,D t]) (no:∀p:Role,¬Free F [s,t,D s,D t,X i,X j,X p]):
    Know (Gen F [s,t,X i,X j,D s,D t]) (cross X):=by
  let S:=Gen F [s,t,X i,X j,D s,D t]
  have x (p:Role):Know S (X p):=by
    apply Know.of_dep h.ch (Gen.base _ _)
    apply Classical.byContradiction
    intro u
    apply no p
    apply rank_transport h.base (add_last h.base f u) (by simp)
    intro i m;apply Gen.has;simp at m ⊢;grind
  have r (i j k:Role) (d:i≠k):Know S (Pendulum.ratio X i j k):=by
    have b:=Know.base S
    refine b.mul (b.sub (x j) (x k)) (b.inv (b.sub (x i) (x k)) ?_)
    have e:=h.diff _ _ d
    grind
  exact (Know.base S).mul (r _ _ _ (by simp)) (r _ _ _ (by simp))

theorem widen (h:Free (Gen F [x,y]) [D x,D y]):Rise D F x y 1:=by
  intro d
  have j:steps D x y 1=[x,y]:=rfl
  rw [j] at d
  cases h with | cons a _=>exact a d.1

/-- If no angle extends the chosen pair to rank seven, a stationary cross-ratio
is algebraic over the moving base whenever the two labels have two free
velocity coordinates each and each has at least one fresh acceleration. -/
theorem Board.fixed (h:Board D F X Y n s t) (q:2≤n) (d:i≠j)
    (a:Free F [s,t,X i,X j])
    (l:Free (Gen F [X i,Y i]) [D (X i),D (Y i)])
    (r:Free (Gen F [X j,Y j]) [D (X j),D (Y j)])
    (u:Rise D F (X i) (Y i) 2) (v:Rise D F (X j) (Y j) 2)
    (no:∀p:Role,¬Free F [s,t,D s,D t,X i,X j,X p])
    (e:D (cross X)=0):Dep F (cross X):=by
  have f:=h.six d (by omega) (widen l) (widen r) a
  have b:=h.rinse q d u v a (h.nonseven f no) e
  exact h.clean (by omega) d (Know.of_dep h.ch (Gen.base _ _) b) e l r

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.fixed