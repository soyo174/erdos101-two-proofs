import PipitSeven101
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


theorem advance (b:Base F) (f:Free F (steps D x y k)) (n:¬Low D F x y k):
    Free F (steps D x y (k+1)):=by
  have a:Free (Gen F (steps D x y k)) [power D x k,power D y k]:=
    .cons (fun h=>n (.inr h)) (.cons (fun h=>n (.inl h)) .nil)
  have j:=Pendulum.joint b f a
  apply rank_transport b j (by simp [steps];omega)
  intro i e;apply Gen.has
  rcases List.mem_append.mp e with e|e
  · exact inside (Nat.le_succ _) D x y e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · exact inX _ _ _ (Nat.lt_succ_self _)
  exact inY _ _ _ (Nat.lt_succ_self _)

theorem twice (ch:Unramified K) (b:Base F) (r:Relay D F X Y n)
    (col:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (pos:∀i,Free F [X i,Y i]) (a:D.stable F)
    (nn:2*k≤n) (d₁:i≠j) (d₂:i≠o) (d₃:j≠o)
    (f:Free F [s,t,X i,X j,X o]) (u:¬Free F [s,t,D s,D t,X i,X j,X o]):
    Free F (steps D (X i) (Y i) k):=by
  induction k with
  | zero=>exact .nil
  | succ k ih=>
    exact advance b (ih (by omega)) (fun h=>u (seven ch b r col d gain pos a nn d₁ d₂ d₃ h f))

end
end Array101.Pipit

#print axioms Array101.Pipit.twice