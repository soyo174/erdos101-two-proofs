import ApertureSheaf101
/- Two independent frozen partners carry the same column of normal variations around a moving cross-ratio. -/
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

def Relay (D:Pen K) (S:K→Prop) (X Y:Role→K) (n:Nat):Prop:=
  ∀i j:Role,i≠j→∀P:Pen K,P.quiet S→∃Q:Pen K,Q.quiet S ∧
    ∀k:Nat,k≤n→Q (power D (X i) k)=P (power D (X i) k) ∧
      Q (power D (Y i) k)=P (power D (Y i) k) ∧
      Q (power D (X j) k)=0 ∧ Q (power D (Y j) k)=0

def ratio (X:Role→K) (i j k:Role):K:=(X j-X k)*(X i-X k)⁻¹

theorem send (relay:Relay D S X Y n) (line:∀i,Y i=s*X i+t)
    (d:∀i j:Role,i≠j→X i≠X j) (i j k:Role) (u:i≠k) (a:P.quiet S):
    ∃Q:Pen K,Q.quiet S ∧
      ∀r:Nat,r≤n→normal D s (X j) (Y j) Q r=ratio X i j k*normal D s (X i) (Y i) P r:=by
  obtain ⟨Q,e,w⟩:=relay i k u P a
  refine ⟨Q,e,?_⟩
  intro r h
  have b (l:Role):normal D s (X l) (Y l) Q r=iter D Q r s*X l+iter D Q r t:=by
    unfold normal
    rw [(iter D Q r).along (line l)]
    grind
  have q:normal D s (X i) (Y i) Q r=normal D s (X i) (Y i) P r:=by
    unfold normal
    rw [iter_same (Q:=P) (D:=D) (n:=r) (x:=X i) (fun m p=>(w _ (Nat.le_trans p h)).1),
      iter_same (Q:=P) (D:=D) (n:=r) (x:=Y i) (fun m p=>(w _ (Nat.le_trans p h)).2.1)]
  have z:normal D s (X k) (Y k) Q r=0:=by
    unfold normal
    have a:iter D Q r (X k)=0:=iter_nul (fun _ p=>(w _ (Nat.le_trans p h)).2.2.1)
    have c:iter D Q r (Y k)=0:=iter_nul (fun _ p=>(w _ (Nat.le_trans p h)).2.2.2)
    rw [a,c];grind
  rw [←q,b,b]
  rw [b] at z
  have c:=Field.mul_inv_cancel (show X i-X k≠0 from fun h=>d i k u (by grind))
  unfold ratio
  grind

theorem promote (ch:Unramified K) (relay:Relay D S X Y n) (line:∀i,Y i=s*X i+t)
    (d:∀i j:Role,i≠j→X i≠X j) (i j k l:Role) (u:i≠k) (v:j≠l)
    (gain:D (ratio X j i l*ratio X i j k) ≠0)
    (a:P.quiet S) (g:quiet D s (X i) (Y i) P m)
    (f:normal D s (X i) (Y i) P m≠0) (m₀:m<n):
    ∃Q:Pen K,Q.quiet S ∧ quiet D s (X i) (Y i) Q (m+1) ∧
      normal D s (X i) (Y i) Q (m+1)≠0:=by
  obtain ⟨Q,b,w⟩:=send relay line d i j k u a
  obtain ⟨U,c,h⟩:=send relay line d j i l v b
  let z:=ratio X j i l*ratio X i j k
  have p (r:Nat) (q:r≤n):normal D s (X i) (Y i) U r=z*normal D s (X i) (Y i) P r:=by
    rw [h _ q,w _ q];unfold z;grind
  refine ⟨U.minus P z,c.sub a _,?_,?_⟩
  · intro r q
    have y:quiet D s (X i) (Y i) P r:=fun j e=>g j (by omega)
    rw [scale _ y, p _ (by omega)];grind
  rw [shift _ g,p _ (by omega)]
  have l:((m+1:Nat):K)≠0:=ch _ (Nat.succ_pos _)
  have r:D z≠0:=gain
  grind

theorem jets (ch:Unramified K) (b:Base S) (relay:Relay D S X Y n)
    (line:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j) (i j k l:Role) (u:i≠k) (v:j≠l)
    (gain:D (ratio X j i l*ratio X i j k)≠0) (f:Free S [X i,Y i]):
    Spout D S s (X i) (Y i) n:=by
  intro m h
  induction m with
  | zero=>
    obtain ⟨_,Q,_,e,_,_,x,y⟩:=directions ch b f
    exact ⟨Q,e,fun _ h=>by omega,by simp only [normal,iter,x,y];grind⟩
  | succ m ih=>
    obtain ⟨P,a,g,w⟩:=ih (by omega)
    exact promote ch relay line d i j k l u v gain a g w h
def cross (X:Role→K):K:=ratio X .B .A .D*ratio X .A .B .C

theorem flip (x y:K):(-x)*(-y)⁻¹=x*y⁻¹:=by
  by_cases h:y=0
  · rw [h];grind
  have h₁:=Field.mul_inv_cancel h
  have h₂:=Field.mul_inv_cancel (show -y≠0 by grind)
  grind

theorem reflected (X:Role→K) (i j k:Role):
    ratio X i j k=(X k-X j)*(X k-X i)⁻¹:=by
  unfold ratio
  rw [show X j-X k=-(X k-X j) by grind,show X i-X k=-(X k-X i) by grind,flip]

theorem every (ch:Unramified K) (b:Base S) (relay:Relay D S X Y n)
    (line:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (i:Role) (f:Free S [X i,Y i]):
    Spout D S s (X i) (Y i) n:=by
  have sw:ratio X .D .C .B*ratio X .C .D .A=cross X:=by
    rw [reflected,reflected X .C .D .A]
    unfold cross ratio;grind
  cases i
  · exact jets ch b relay line d .A .B .C .D (by simp) (by simp) gain f
  · exact jets ch b relay line d .B .A .D .C (by simp) (by simp) (by rw [CommSemiring.mul_comm];exact gain) f
  · exact jets ch b relay line d .C .D .A .B (by simp) (by simp) (by rw [sw];exact gain) f
  exact jets ch b relay line d .D .C .B .A (by simp) (by simp) (by rw [CommSemiring.mul_comm,sw];exact gain) f

end Pendulum

end
end Aperture101.Motion
