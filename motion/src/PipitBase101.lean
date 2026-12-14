import WrenSeven101
import ApertureBrass101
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


def Low (D:Pen K) (F:K→Prop) (x y:K) (k:Nat):Prop:=
  Dep (Gen (Gen F (steps D x y k)) [power D x k]) (power D y k) ∨
  Dep (Gen F (steps D x y k)) (power D x k)

theorem inside (u:m≤n) (D:Pen K) (x y:K):steps D x y m ⊆ steps D x y n:=by
  intro i e
  rcases List.mem_append.mp e with a|b
  · obtain ⟨j,f,rfl⟩:=List.mem_map.mp a
    exact inX _ _ _ (Nat.lt_of_lt_of_le (List.mem_range.mp f) u)
  obtain ⟨j,f,rfl⟩:=List.mem_map.mp b
  exact inY _ _ _ (Nat.lt_of_lt_of_le (List.mem_range.mp f) u)

theorem cover (a:P.quiet F) (u:∀j,j<k→P (power D x j)=0)
    (v:∀j,j<k→P (power D y j)=0):P.quiet (Gen F (steps D x y k)):=by
  apply a.gen
  intro i e
  rcases List.mem_append.mp e with l|r
  · obtain ⟨j,f,rfl⟩:=List.mem_map.mp l
    exact u j (List.mem_range.mp f)
  obtain ⟨j,f,rfl⟩:=List.mem_map.mp r
  exact v j (List.mem_range.mp f)

theorem lift (ch:Unramified K) (a:l⊆l') (z:x∈l')
    (no:¬Dep (Gen F l) x):
    ∃P:Pen K,P.quiet (Gen F l) ∧ P.stable (Gen F l') ∧ P x=1:=by
  obtain ⟨Q,c,r⟩:=move_one ch (Gen.base _ _) no z
  obtain ⟨P,f⟩:=wind ch (Gen.base _ _) Q
  have b₀:Below (Gen F l') (Gen (Gen F l) l'):=Gen.down (Gen.sub _ _) (List.Subset.refl _)
  have b₁:Below (Gen (Gen F l) l') (Gen F l'):=Gen.into (Gen.base _ _)
    (Gen.down (.self _) a) (fun _ m=>Gen.has _ m)
  refine ⟨P,fun i h=>(f (Gen.sub _ _ h)).trans (c _ h),?_,(f (Gen.has _ z)).trans r⟩
  intro i h
  rw [f (b₀ h)]
  exact b₁ (Q.val (b₀ h))

theorem next (D P:Pen K) (n:Nat):iter D P (n+1)=(iter D P n).bracket D:=by
  induction n generalizing P with
  | zero=>rfl
  | succ n ih=>exact ih (P.bracket D)

theorem first (u:∀j,j<k→P (power D x j)=0):iter D P k x=P (power D x k):=by
  induction k generalizing P with
  | zero=>rfl
  | succ k ih=>
    rw [iter,ih]
    · simp only [Pen.bracket,power_next,u k (Nat.lt_succ_self _),D.zero];grind
    intro j h
    simp only [Pen.bracket,power_next,u j (by omega),u (j+1) (by omega),D.zero];grind

theorem uncover (a:∀j,j<k→iter D P j x=0):∀j,j<k→P (power D x j)=0:=by
  intro j h
  induction j using Nat.strongRecOn with
  | ind j ih=>
    rw [←first (fun r m=>ih r m (Nat.lt_trans m h))]
    exact a j h

theorem calm (q:P.quiet F) (a:D.stable F) (k:Nat):(iter D P k).quiet F:=by
  induction k with
  | zero=>exact q
  | succ k ih=>
    rw [next]
    intro i e
    simp only [Pen.bracket,ih (a e),ih e,D.zero];grind

structure Board (D:Pen K) (F:K→Prop) (X Y:Role→K) (n:Nat) (s t:K):Prop where
  ch:Unramified K
  base:Base F
  relay:Relay D F X Y n
  col:∀i,Y i=s*X i+t
  diff:∀i j:Role,i≠j→X i≠X j
  pos:∀i,Free F [X i,Y i]
  stable:D.stable F

theorem Board.slope (h:Board D F X Y n s t) (i:Role) (l:k≤n+1):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) k)) ∧ P s≠0:=by
  obtain ⟨j,d⟩:∃j:Role,j≠i:=by
    cases i
    · exact ⟨.B,by simp⟩
    all_goals exact ⟨.A,by simp⟩
  obtain ⟨_,Q,_,q,_,_,c,f⟩:=directions h.ch h.base (h.pos j)
  obtain ⟨P,a,b⟩:=h.relay _ _ d Q q
  refine ⟨P,cover a (fun m e=>(b m (by omega)).2.2.1) (fun m e=>(b m (by omega)).2.2.2),?_⟩
  have g:=b 0 (Nat.zero_le _)
  simp only [power] at g
  have x:=P.along (h.col i)
  have y:=P.along (h.col j)
  grind

end
end Array101.Pipit

#print axioms Array101.Pipit.Board.slope