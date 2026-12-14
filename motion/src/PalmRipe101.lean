import PalmRate101
namespace Array101.OrderCut.Partition
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1200000
variable {V H:Type} {p:Partition V H} {P:Family} {N D m q n K I:Nat}

def scraps (p:Partition V H) (I:Nat) :=
  total p.s fun i=>if I*p.w i<p.value then p.w i else 0

theorem CoversMass.low (h:p.CoversMass) {i:H} (a:i∈p.s) : p.w i≤p.piece i:=by
  have b:=h.ac _ a
  unfold piece ledger
  unfold rent at b
  omega

theorem Legal.tall (h:p.Legal P N) :
    N+N≤p.value:=by
  have:=h.ac;have:=h.bd
  unfold value ledger;omega

def Eligible (P:Family) (D m q n a b c d:Nat) :=
  P a b c d n ∧ 0<n ∧ ledger a b c d≤D*n ∧ cost m a b c d≤q*n ∧
  ∀n',0<n'→n'<n→∀x y z w,P x y z w n'→n'≤ledger x y z w→
    ¬cost m x y z w*(n*n)≤cost m a b c d*(n'*n')

theorem Legal.abundance (h:p.Legal P N) (f:p.CoversMass)
    (good:Eligible P D (mesh D) q N p.a.length p.b.length p.c.length p.d.length)
    (hard:Hard P (mesh D) q K) (_qp:0<q) (small:q≤unit (mesh D)*D)
    (len:I*K<N) (big:mesh D≤N) :
    p.value<2*q*p.scraps I := by
  obtain ⟨_,np,de,pr,lo⟩:=good
  change p.due (mesh D)≤q*N at pr
  change p.value≤D*N at de
  apply Nat.lt_of_not_ge
  intro no
  rw [Nat.mul_assoc] at no
  have dec: p.due (mesh D)≤total p.s (p.owed (mesh D))+p.value:=by
    have e:(q-1)*total p.s p.w ≤total p.s (p.owed (mesh D))+q*p.scraps I := by
      unfold scraps
      rw [←total_const,←total_const,← total_plus]
      refine total_mono _ fun i ii=>?_
      by_cases bg:K<p.w i
      · have v:q*p.w i≤p.owed (mesh D) i+p.w i:=hard _ _ _ _ _ (h.recur _ ii) bg (f.low ii)
        rw [Nat.sub_mul,Nat.one_mul];omega
      have m':I*p.w i<p.value:=Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left I (Nat.le_of_not_lt bg)) len)
        (Nat.le_trans (by omega : N≤N+N) h.tall)
      rw [if_pos m'];exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le q _)) (by omega)
    have k:=Nat.le_trans (Nat.mul_le_mul_left _ h.pay) e
    rw [Nat.sub_mul,Nat.one_mul] at k
    have:=h.tall
    omega
  obtain ⟨i,ii,gi⟩:=h.giant f np big de dec
  have pay:=h.drop f np de ii gi _ (Nat.le_trans pr (Nat.mul_le_mul_right N small))
  have positive:0<p.w i:=by
    unfold gate at gi
    rw [Nat.add_mul] at gi
    omega
  exact lo _ positive (h.shrink _ ii) _ _ _ _ (h.recur _ ii) (f.low ii) pay

theorem Big.choose (g:Big P D) :
    ∃q,0<q ∧ ∀I N,∃n a b c d,N<n ∧
    Eligible P (2*D) (mesh (2*D)) q n a b c d ∧
    ∀ {V H:Type} (p : Partition V H),p.a.length=a→p.b.length=b→p.c.length=c→p.d.length=d→
      p.Legal P n→p.CoversMass→p.value<2*q*p.scraps I := by
  let m:=mesh (2*D)
  obtain ⟨q,K,h,k,u,e⟩:=g.rate m
  refine ⟨q,h,?_⟩
  intro I N
  obtain ⟨n,a,b,c,d,z,sz,l,bill,step⟩:=compact k u (I*K+N+m)
  have good:Eligible P (2*D) m q n a b c d:= ⟨z,by omega,l,bill,step⟩
  refine ⟨_,_,_,_,_,by omega,good,?_⟩
  intro V H p ea eb ec ed legal cover
  subst a b c d
  exact legal.abundance cover good e h k (by omega) (show m≤n by omega)
end
end Array101.OrderCut.Partition
#print axioms Array101.OrderCut.Partition.Big.choose
