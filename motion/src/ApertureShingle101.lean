import AperturePulley101
/- No finite-type D-stable carrier of the label coordinates on a changing cross-ratio. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

theorem iter_inside (v:D.stable T) (a:T x) (n:Nat):T (power D x n):=by
  induction n generalizing x with
  | zero=>exact a
  | succ n ih=>exact ih (v a)

theorem no_carry (ch:Unramified K) (b:Base S) (relay:Relay D S X Y n)
    (line:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (i:Role) (f:Free S [X i,Y i])
    (e:D.stable (Arena S l)) (u:Arena S l (X i)) (v:Arena S l (Y i)):n<l.length:=by
  apply rank ch (every ch b relay line d gain i f)
  intro k _
  exact ⟨Know.dep ch (Gen.base _ _) (iter_inside e u k),
    Know.dep ch (Gen.base _ _) (iter_inside e v k)⟩

theorem accelerates (ch:Unramified K) (b:Base S) (relay:Relay D S X Y n)
    (line:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (i:Role) (f:Free S [X i,Y i]) (a:D.stable S) (nn:4≤n):
    ¬(Dep (Gen S [X i,Y i,D (X i),D (Y i)]) (D (D (X i))) ∧
      Dep (Gen S [X i,Y i,D (X i),D (Y i)]) (D (D (Y i)))):=by
  intro p
  let l:=[X i,Y i,D (X i),D (Y i)]
  have e:D.stable (Arena S l):=by
    apply Pen.carry (fun _ h=>Arena.sub _ _ (a h))
    intro z z₀
    simp [l] at z₀
    rcases z₀ with rfl|rfl|rfl|rfl
    · exact Arena.has _ (by simp [l])
    · exact Arena.has _ (by simp [l])
    · exact Know.of_dep ch (Gen.base _ _) p.1
    exact Know.of_dep ch (Gen.base _ _) p.2
  exact Nat.not_lt_of_le nn (no_carry ch b relay line d gain i f e
    (Arena.has _ (by simp [l])) (Arena.has _ (by simp [l])))

theorem moves (ch:Unramified K) (b:Base S) (relay:Relay D S X Y n)
    (line:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (i:Role) (f:Free S [X i,Y i]) (a:D.stable S) (nn:2≤n):
    ¬(Dep (Gen S [X i,Y i]) (D (X i)) ∧ Dep (Gen S [X i,Y i]) (D (Y i))):=by
  intro p
  let l:=[X i,Y i]
  have e:D.stable (Arena S l):=by
    apply Pen.carry (fun _ h=>Arena.sub _ _ (a h))
    intro z z₀
    simp [l] at z₀
    rcases z₀ with rfl|rfl
    · exact Know.of_dep ch (Gen.base _ _) p.1
    exact Know.of_dep ch (Gen.base _ _) p.2
  exact Nat.not_lt_of_le nn (no_carry ch b relay line d gain i f e
    (Arena.has _ (by simp [l])) (Arena.has _ (by simp [l])))

end Pendulum

end
end Aperture101.Motion
