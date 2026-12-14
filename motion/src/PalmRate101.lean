import PalmGain101
namespace Array101.OrderCut.Partition
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1400000
variable {V H:Type} {s:List H} {p:Partition V H} {P:Family} {N D m q n K I:Nat}

theorem least_cost {P:Nat→Prop} (a:P n):∃m,P m ∧ ∀k,P k→m≤k:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases e:∃k,k<n ∧ P k
    · obtain ⟨k,q,g⟩:=e
      exact ih _ q g
    exact ⟨_,a,fun k w=>Nat.le_of_not_lt (fun h=>e ⟨k,h,w⟩)⟩

theorem price_pos (m:Nat):0<unit m:=Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

def Alive (P:Family) (m q:Nat) := ∀N,∃a b c d n,P a b c d n ∧ N<n ∧
    n≤ledger a b c d ∧ cost m a b c d≤q*n

def Hard (P:Family) (m q K:Nat) :=∀a b c d n,P a b c d n→K<n→n≤ledger a b c d→
  q*n≤cost m a b c d+n

theorem Big.rate (g:Big P D) (m:Nat) :
    ∃q K:Nat,0<q ∧ q≤unit m*(2*D) ∧ Alive P m q ∧ Hard P m q K:=by
  have a:Alive P m (unit m*(2*D)):=by
    intro N
    obtain ⟨a,b,c,d,n,w,z,l,u⟩:=g N
    refine ⟨a,b,c,d,n,w,z,l,Nat.le_trans (cost_bound ..).2 ?_⟩
    have:=Nat.mul_le_mul_left (2*unit m) u
    grind
  obtain ⟨q,h,f⟩:=least_cost (P:=Alive P m) a
  have pq:0<q:=by
    obtain ⟨a,b,c,d,n,_,j,p,w⟩:=h 0
    have le:=Nat.le_trans (cost_bound m a b c d).1 w
    exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le
      (Nat.mul_pos (price_pos _) (Nat.lt_of_lt_of_le j p)) le)
  have t:∃K,Hard P m q K:=by
    apply Classical.byContradiction
    intro no
    have r:Alive P m (q-1):= by
      intro N
      apply Classical.byContradiction
      intro u
      apply no; refine ⟨N,?_⟩
      intro a b c d n w j p
      have l:¬cost m a b c d≤(q-1)*n:=fun v=>u ⟨_,_,_,_,_,w,j,p,v⟩
      rw [Nat.sub_mul,Nat.one_mul] at l;omega
    have:=f _ r;omega
  obtain ⟨k,u⟩:=t
  exact ⟨_,_,pq,f _ a,h,u⟩

def Ripe (P:Family) (m D q M n:Nat) :=
  ∃a b c d,P a b c d n ∧ 0<n ∧ n≤ledger a b c d ∧ cost m a b c d≤q*n ∧
    cost m a b c d*M≤unit m*D*(n*n)

theorem compact (c:q≤unit m*D) (a:Alive P m q) (N:Nat) :
    ∃n x y z w,P x y z w n ∧ N<n ∧ ledger x y z w≤D*n ∧
    cost m x y z w≤q*n ∧ ∀n',0<n'→n'<n→∀x' y' z' w',P x' y' z' w' n'→
    n'≤ledger x' y' z' w'→¬cost m x' y' z' w'*(n*n)≤cost m x y z w*(n'*n') := by
  let M:=D*N+1
  obtain ⟨x,y,z,w,n,r,b,p,l⟩:=a M
  have some:Ripe P m D q M n:=by
    refine ⟨x,y,z,w,r,by omega,p,l,?_⟩
    have:=Nat.mul_le_mul (Nat.le_trans l (Nat.mul_le_mul_right n c)) (Nat.le_of_lt b)
    rwa [Nat.mul_assoc (unit m*D)] at this
  obtain ⟨j,⟨u,v,i,h,t,g,k,e,bill⟩,lo⟩:=least_cost (P:=Ripe P m D q M) some
  have up:=Nat.le_trans e (Nat.mul_le_mul_right j c)
  have den:ledger u v i h≤D*j:=by
    rw [Nat.mul_assoc] at up
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (cost_bound ..).1 up) (price_pos _)
  have enough:N<j:=by
    have min:=Nat.le_trans (Nat.mul_le_mul_left (unit m) k) (cost_bound m u v i h).1
    have h₁:=Nat.le_trans (Nat.mul_le_mul_right M min) bill
    have eq:M≤D*j:=by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (price_pos m) g)
      exact Nat.le_trans h₁ (Nat.le_of_eq (by grind))
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    unfold M at eq;omega
  refine ⟨j,u,v,i,h,t,enough,den,e,?_⟩
  intro j' gp smaller x' y' z' w' seed low hit
  have c₁:cost m x' y' z' w'≤q*j':=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos g g)
    have old:=Nat.mul_le_mul_right (j'*j') e
    have cmp:=Nat.mul_le_mul_left (q*j*j') (Nat.le_of_lt smaller)
    grind
  have c₂:cost m x' y' z' w'*M≤unit m*D*(j'*j'):=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos g g)
    have old:=Nat.mul_le_mul_right (j'*j') bill
    have step:=Nat.mul_le_mul_right M hit
    grind
  exact (Nat.not_le_of_lt smaller) (lo _ ⟨_,_,_,_,seed,gp,low,c₁,c₂⟩)

end
end Array101.OrderCut.Partition
#print axioms Array101.OrderCut.Partition.compact
