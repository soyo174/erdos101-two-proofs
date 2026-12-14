import RailDyadic101
namespace Array101.Rill
open Array101.Rail Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {P F L:List (K×K)} {p v:K×K} {b n d H M k m w r R A B:Nat}
  {W Q:K×K→Nat}

theorem dominant (bp:0<b) (np:P.Nodup) (nf:F.Nodup)
    (high:∀p∈P,6*b≤visits F p)
    (large:∀p∈P,F.length≤b*visits F p) : P.length≤52*b:=by
  let k:=max b (F.length/(6*b))
  have bk:b≤k:=Nat.le_max_left .. 
  have kp:0<k:=by omega
  have paid:F.length≤12*b*k:=by
    have j:=Nat.mod_lt F.length (by omega:0<6*b)
    have r:=Nat.mod_add_div F.length (6*b)
    have i:=Nat.mul_le_mul_left (6*b) (Nat.le_max_right b (F.length/(6*b)))
    change 6*b*(F.length/(6*b))≤6*b*k at i
    have g:=Nat.le_mul_of_pos_right (6*b) kp
    rw [show 12*b*k=2*(6*b*k) by grind]
    omega
  have q (x) (h:x∈P) : 6*k≤visits F x:=by
    have r:=large x h
    have s:=Nat.div_mul_le_self F.length (6*b)
    by_cases m:F.length/(6*b)≤b
    · rw [show k=b from Nat.max_eq_left m]
      exact high x h
    rw [show k=F.length/(6*b) from Nat.max_eq_right (by omega)]
    apply Nat.le_of_mul_le_mul_left _ bp
    exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans s r)
  have g:=rich np nf kp q
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide:0<3) (Nat.pow_pos kp (n:=3)))
  have h:=(Nat.add_le_add (Nat.mul_le_mul_left (k^2) paid) (Nat.pow_le_pow_left paid 2))
  refine Nat.le_trans g (Nat.le_trans h ?_)
  have d:=Nat.mul_le_mul_left (144*b*k^2) bk
  grind

def unitFee (F:List (K×K)) (Q:K×K→Nat) (M:Nat) (x:K×K) :=
  Q x*(visits F x*M)

theorem very_high (bp:0<b) (np:P.Nodup) (nf:F.Nodup)
    (high:∀p∈P,6*b^2≤visits F p)
    (large:∀p∈P,F.length≤b^2*visits F p)
    (pin:∀p∈P,52*b^3*Q p≤n) (M:Nat):
    b*total P (unitFee F Q M)≤F.length*M*n:=by
  let v:=F.length*M
  have lim:=dominant (Nat.pow_pos bp (n:=2)) np nf high large
  have pay:b*total P (unitFee F Q M)≤v*(b*total P Q):=by
    have f:total P (unitFee F Q M)≤v*total P Q:=by
      rw [←total_const]
      refine total_mono _ ?_
      intro i _
      unfold unitFee
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cntCap _ _))
    rw [←Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ f
  refine Nat.le_trans pay (Nat.mul_le_mul_left _ ?_)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide:0<52) (Nat.pow_pos bp (n:=2)))
  rw [←Nat.mul_assoc,show 52*b^2*b=52*b^3 by grind,←total_const]
  exact Nat.le_trans (total_le _ _ _ pin) (Nat.mul_le_mul_right _ lim)

theorem young (u v:Nat):u*v≤u^2+v^2:=by
  rw [Nat.pow_two,Nat.pow_two]
  rcases Nat.le_total u v with h|h
  · exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_left ..)
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right ..)

theorem medium (bp:0<b) (np:P.Nodup) (nf:F.Nodup)
    (high:∀p∈P,6*b^2≤visits F p)
    (upper:∀p∈P,b^2*visits F p≤F.length)
    (e:total P (fun i=>(Q i)^2)≤d*n^2) (z:0<n) (M:Nat):
    b*total P (unitFee F Q M)≤F.length*M*((d+216)*n):=by
  let v:=F.length*M
  let cost:=fun p=>(visits F p*M)^2
  by_cases em : v=0
  · have f:=total_le P (unitFee F Q M) 0 (fun i _=>by
      have :visits F i*M=0:=Nat.eq_zero_of_le_zero
        (Nat.le_trans (Nat.mul_le_mul_right _ (cntCap F (passes i))) (Nat.le_of_eq em))
      simp [unitFee,this])
    simp [Nat.eq_zero_of_le_zero (by simpa using f : total P (unitFee F Q M)≤0)]
  have up (p) (h:p∈P):(b^2)^2*cost p≤(F.length*M)^2:=by
    unfold cost
    rw [←Nat.mul_pow,←Nat.mul_assoc]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (upper _ h)) 2
  have low:=cheap cost np nf (Nat.pow_pos bp (n:=2)) high up (fun _ _=>Nat.le_refl _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega:0<v) z)
  rw [←Nat.mul_assoc,←total_const]
  have r:total P (fun p=>v*n*b*unitFee F Q M p)≤
      v^2*total P (fun p=>(Q p)^2)+ (n^2*b^2)*total P cost:=by
    rw [←total_const,←total_const,←total_plus]
    apply total_mono
    intro p _
    have j:=young (v*Q p) (n*b*(visits F p*M))
    simp only [Nat.mul_pow] at j
    unfold cost unitFee
    rw [Nat.mul_pow (visits F p) M,show v*n*b*(Q p*(visits F p*M))=v*Q p*(n*b*(visits F p*M)) by grind]
    exact j
  refine Nat.le_trans r (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ e)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _)) (Nat.mul_le_mul_left _ low))) ?_)
  unfold v
  exact Nat.le_of_eq (by grind)

theorem layer (bp:0<b) (np:P.Nodup) (nf:F.Nodup) (high:∀p∈P,6*b^2≤visits F p)
    (e:total P (fun i=>(Q i)^2)≤d*n^2)
    (pin:∀p∈P,52*b^3*Q p≤n) (z:0<n) (M:Nat):
    b*total P (unitFee F Q M)≤F.length*M*((d+217)*n):=by
  let crit:=fun p=>b^2*visits F p≤F.length
  let L:=Hol.select P crit
  let R:=Hol.select P fun p=>¬crit p
  have s:L.Sublist P:=List.filter_sublist
  have t:R.Sublist P:=List.filter_sublist
  have f:=medium bp (np.sublist s) nf (fun i h=>high _ (s.subset h))
    (fun i h=>(select_in h).2) (Nat.le_trans (total_sub s _) e) z M
  have g:=very_high bp (np.sublist t) nf (fun i h=>high _ (t.subset h))
    (fun i h=>Nat.le_of_not_ge (select_in h).2) (fun i h=>pin _ (t.subset h)) M
  rw [←Abel.sumPart P crit,Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add f g) (Nat.le_of_eq (by grind))

end
end Array101.Rill
#print axioms Array101.Rill.layer