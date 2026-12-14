import PalmWall101
namespace Array101.OrderCut.Partition
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1200000

variable {V H:Type} {s:List H} {p:Partition V H} {P:Family} {N D m:Nat}

def boxFee (D:Nat):=(4*D+2)*D
def gate (D:Nat):=256*D*D*boxFee D+2
def mesh (D:Nat):=20*gate D*gate D*boxFee D*(D+boxFee D+1)+1

theorem first_break (w:H→Nat) {r j:Nat} (hj:0<j) (b:j≤r*total s w) :
    ∃l i t,s=l++i::t ∧ r*total l w<j ∧ j≤r*(total l w+w i) := by
  induction s generalizing j with
  | nil => simp [total] at b;omega
  | cons x s ih =>
    by_cases k:j≤r*w x
    · exact ⟨[],x,s,rfl,by simpa [total] using hj,by simpa [total] using k⟩
    change j≤r*(w x+total s w) at b
    rw [Nat.mul_add] at b
    obtain ⟨l,i,t,d,u,v⟩:=ih (j:=j-r*w x) (by omega) (by omega)
    refine ⟨x::l,i,t,by simp [d],?_,?_⟩
    · change r*(w x+total l w)<j
      rw [Nat.mul_add];omega
    change j≤r*(w x+total l w+w i)
    rw [Nat.add_assoc,Nat.mul_add];omega

theorem batched (w:H→Nat) (n:0<N) (d:0<D) (b:N≤total s w)
    (h:∀i∈s,w i≤N ∧ N≤D*(N-w i)) :
    ∃l r,s=l++r ∧ N≤(2*D)*total l w ∧ N≤(2*D)*total r w := by
  obtain ⟨l,i,t,rfl,u,v⟩:=first_break w n (Nat.le_trans b (Nat.le_mul_of_pos_left _ (by omega:0<2*D)))
  obtain ⟨le,fee⟩:=h i (by simp)
  refine ⟨l++[i],t,by simp,by simpa [total] using v,?_⟩
  have eq:total (l++i::t) w=total l w+(w i+total t w):=by simp [total]
  have pay:=Nat.mul_le_mul_left (2*D) b
  rw [eq,Nat.mul_add,Nat.mul_add] at pay
  rw [Nat.mul_sub] at fee
  have k:=Nat.mul_le_mul_left D le
  grind

private theorem too_wide {T l r S:Nat} (pp:0<N) (pc:mesh D≤N)
    (low:S^2≤boxFee D*N) (t:T≤D*N) (left:N≤(2*gate D)*l) (right:N≤(2*gate D)*r)
    (big:mesh D*(l*r)≤5*S*(S*(T+S*S)+mesh D)) : False := by
  let K:=boxFee D
  let G:=gate D
  let M:=mesh D
  have sq:S*S≤K*N:=by simpa only [Nat.pow_two] using low
  have sm:S≤K*N:=by
    by_cases a:S=0
    · omega
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega :0<S)) sq
  have hand:M*(l*r)≤5*K*(D+K+1)*(N*N):=by
    have a:=Nat.mul_le_mul sq (Nat.add_le_add t sq)
    have b:=Nat.mul_le_mul sm pc
    change M*(l*r)≤5*S*(S*(T+S*S)+M) at big
    change S*M≤_ at b
    grind
  have both:=Nat.mul_le_mul left right
  have q:=Nat.le_trans (Nat.mul_le_mul_left M both)
    (show M*(2*G*l*(2*G*r))≤(M-1)*(N*N) from ?_)
  have pj:M>0:=by unfold M mesh;omega
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right q (Nat.mul_pos pp pp))) (by omega))
  have mult:=Nat.mul_le_mul_left (4*G*G) hand
  have eq:M-1=20*G*G*K*(D+K+1):=Nat.add_sub_cancel _ _
  rw [eq]
  grind

theorem Legal.giant (h:p.Legal P N) (f:p.CoversMass) (pp:0<N)
    (pm:mesh D≤N) (den:p.value≤D*N)
    (near:p.due (mesh D)≤total p.s (p.owed (mesh D))+p.value) :
    ∃i∈p.s,gate D*(N-p.w i)<N := by
  apply Classical.byContradiction
  intro no
  have u:∀i∈p.s,p.w i≤N ∧ N≤gate D*(N-p.w i):=fun i q=>
    ⟨Nat.le_of_lt (h.shrink _ q),Nat.le_of_not_lt fun w=>no ⟨i,q,w⟩⟩
  obtain ⟨l,r,e,x,y⟩:=batched _ pp (by unfold gate;omega) h.pay u
  have w:p.width^2≤boxFee D*N:=by
    refine Nat.le_trans (square_roles pp h.ac h.bd den) ?_
    rw [boxFee,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ den
  exact too_wide pp pm w den x y (h.split_cap f (by unfold mesh;omega) near e)
end
end Array101.OrderCut.Partition
#print axioms Array101.OrderCut.Partition.Legal.giant
