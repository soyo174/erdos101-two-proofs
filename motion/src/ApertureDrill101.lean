import ApertureBox101
/- A moving gain raises the order of a normal variation by a Lie commutator. -/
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

def power (D:Pen K) (x:K):Nat→K
  | 0=>x
  | n+1=>power D (D x) n

theorem power_next (D:Pen K) (x:K) (n:Nat):D (power D x n)=power D x (n+1):=by
  induction n generalizing x with
  | zero=>rfl
  | succ n h=>exact h (D x)

def iter (D P:Pen K):Nat→Pen K
  | 0=>P
  | n+1=>iter D (P.bracket D) n

theorem iter_same (q:∀j,j≤n→P (power D x j)=Q (power D x j)):
    iter D P n x=iter D Q n x:=by
  induction n generalizing P Q x with
  | zero=>exact q 0 (Nat.le_refl _)
  | succ n h=>
    apply h
    intro j u
    change P (D (power D x j))-D (P (power D x j))=Q (D (power D x j))-D (Q (power D x j))
    rw [power_next,q _ (by omega),q _ (by omega)]

theorem iter_nul (q:∀j,j≤n→P (power D x j)=0):iter D P n x=0:=by
  induction n generalizing P x with
  | zero=>exact q 0 (Nat.le_refl _)
  | succ n h=>
    apply h
    intro j u
    change P (D (power D x j))-D (P (power D x j))=0
    rw [power_next,q _ (by omega),q _ (by omega),D.zero];grind

def normal (D:Pen K) (s x y:K) (P:Pen K) (n:Nat):K:=
  iter D P n y-s*iter D P n x

theorem iter_add (r:∀z,W z=P z+Q z) (n:Nat) (x:K):
    iter D W n x=iter D P n x+iter D Q n x:=by
  induction n generalizing W P Q with
  | zero=>exact r x
  | succ n h=>
    apply h
    intro z
    change W (D z)-D (W z)=P (D z)-D (P z)+(Q (D z)-D (Q z))
    rw [r,r,D.add];grind

theorem iter_diff (r:∀z,W z=P z-a*Q z) (n:Nat):
    normal D s x y W (n+1)=normal D s x y ((P.bracket D).minus (Q.bracket D) a) n+
      normal D s x y (Q.minus Q (1-D a)) n:=by
  have g:∀z,(W.bracket D) z=((P.bracket D).minus (Q.bracket D) a) z+
      (Q.minus Q (1-D a)) z:=by
    intro z
    simp only [Pen.bracket,Pen.minus,r,D.sub,D.mul]
    grind
  unfold normal
  rw [iter,iter_add g,iter_add g]
  grind

def quiet (D:Pen K) (s x y:K) (P:Pen K) (n:Nat):Prop:=
  ∀j:Nat,j<n→normal D s x y P j=0

theorem quiet_down (v:quiet D s x y Q (n+1)):quiet D s x y (Q.bracket D) n:=
  fun j h=>v (j+1) (by omega)

theorem scale (a:K) (v:quiet D s x y Q n) (P:Pen K):
    normal D s x y (P.minus Q a) n=normal D s x y P n-a*normal D s x y Q n:=by
  induction n generalizing P Q a with
  | zero=>simp only [normal,iter,Pen.minus];grind
  | succ n h=>
    rw [iter_diff (P:=P) (Q:=Q) (a:=a) (fun _=>rfl),h _ (quiet_down v)]
    have c:quiet D s x y Q n:=fun j p=>v j (by omega)
    rw [h _ c,v n (by omega)]
    change _=normal D s x y (P.bracket D) n-a*normal D s x y (Q.bracket D) n
    grind

theorem shift (a:K) (v:quiet D s x y Q n) (P:Pen K):
    normal D s x y (P.minus Q a) (n+1)=normal D s x y P (n+1)-a*normal D s x y Q (n+1)+
      ((n+1:Nat):K)*D a*normal D s x y Q n:=by
  induction n generalizing P Q with
  | zero=>
    simp only [normal,iter,Pen.bracket,Pen.minus,D.sub,D.mul,Semiring.natCast_succ,
      Semiring.natCast_zero]
    grind
  | succ n h=>
    rw [iter_diff (P:=P) (Q:=Q) (a:=a) (fun _=>rfl),h (quiet_down v),scale _ v]
    rw [Semiring.natCast_succ (n+1)]
    change _=normal D s x y (P.bracket D) (n+1)-a*normal D s x y (Q.bracket D) (n+1)+
      (((n+1:Nat):K)+1)*D a*normal D s x y (Q.bracket D) n
    change _+ (normal D s x y (Q.bracket D) n- (1-D a)*normal D s x y (Q.bracket D) n)=_
    grind
end Pendulum

end
end Aperture101.Motion
