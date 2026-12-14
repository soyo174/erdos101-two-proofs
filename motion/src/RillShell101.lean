import RillLevel101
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

def meter (b:Nat) (W Q:K×K→Nat) (p L:K×K):=
  if passes p L ∧ 2*b^3*W L≤Q p then Q p*W L else 0

def drain (F:List (K×K)) (b:Nat) (W Q:K×K→Nat) (p:K×K):=
  total F (meter b W Q p)

def reserve (b m:Nat) (Q:K×K→Nat) (p:K×K):=
  12*Q p*min (Q p) (b^3*m)

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reserve_mono (rM:r≤M) (b:Nat) (Q:K×K→Nat) (p:K×K):
    reserve b r Q p≤reserve b M Q p:=
  Nat.mul_le_mul_left _ (by have:=Nat.mul_le_mul_left (b^3) rM;omega)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem drain_le (hi:∀L∈F,W L≤M) (b:Nat) (Q:K×K→Nat) (p:K×K):
    drain F b W Q p≤unitFee F Q M p:=by
  unfold drain unitFee visits
  rw [Nat.mul_comm (count F _),←Nat.mul_assoc,count_total,←total_const]
  refine total_mono _ ?_
  intro i h
  have q:=Nat.mul_le_mul_left (Q p) (hi _ h)
  unfold meter yes
  split
  · next g=>rw [if_pos g.1,Nat.mul_one];exact q
  · exact Nat.zero_le _

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem little (hi:∀L∈F,W L≤m) (lo:∀L∈F,m≤2*W L)
    (low:visits F p≤6*b^2) (rM:2*r≤m) (Q:K×K→Nat):
    b*drain F b W Q p+reserve b r Q p≤reserve b m Q p:=by
  by_cases small:b^3*m≤Q p
  · have a:b^3*r≤Q p:=Nat.le_trans (Nat.mul_le_mul_left _ (by omega:r≤m)) small
    unfold reserve
    rw [Nat.min_eq_right small,Nat.min_eq_right a]
    have e:=Nat.mul_le_mul_left b (Nat.le_trans (drain_le hi b Q p)
      (Nat.mul_le_mul_left (Q p) (Nat.mul_le_mul_right m low)))
    have f:=Nat.mul_le_mul_left (6*Q p*b^3) rM
    grind
  have empty:drain F b W Q p≤0:=by
    unfold drain
    refine Nat.le_trans (total_le _ _ 0 ?_) (by simp)
    intro L h
    have v:=Nat.mul_le_mul_left (b^3) (lo L h)
    unfold meter;split <;> grind
  have:=reserve_mono (by omega:r≤m) b Q p
  rw [Nat.eq_zero_of_le_zero empty,Nat.mul_zero,Nat.zero_add]
  exact this

theorem one (bp:0<b) (np:P.Nodup) (nf:F.Nodup)
    (e:total P (fun i=>(Q i)^2)≤d*n^2)
    (pin:∀p∈P,52*b^3*Q p≤n) (z:0<n)
    (hi:∀L∈F,W L≤m) (lo:∀L∈F,m≤2*W L) (rM:2*r≤m):
    b*total P (drain F b W Q)+total P (reserve b r Q) ≤
      2*total F W*((d+217)*n)+total P (reserve b m Q):=by
  let crit:=fun p=>6*b^2≤visits F p
  let L:=Hol.select P crit
  let R:=Hol.select P fun p=>¬crit p
  have s:L.Sublist P:=List.filter_sublist
  have t:R.Sublist P:=List.filter_sublist
  have shell:=layer bp (np.sublist s) nf (fun i h=>(select_in h).2)
    (Nat.le_trans (total_sub s _) e) (fun i h=>pin _ (s.subset h)) z m
  have fee:F.length*m≤2*total F W:=by
    rw [←total_flat,←total_const]
    exact total_mono _ lo
  have pay:b*total L (drain F b W Q)≤2*total F W*((d+217)*n):=
    Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ (fun i _=>drain_le hi b Q i)))
      (Nat.le_trans shell (Nat.mul_le_mul_right _ fee))
  have Rb:b*total R (drain F b W Q)+total R (reserve b r Q)≤total R (reserve b m Q):=by
    rw [←total_const,←total_plus]
    exact total_mono _ (fun _ h=>little hi lo (Nat.le_of_not_ge (select_in h).2) rM Q)
  have Lb:=total_mono L (fun i _=>reserve_mono (by omega:r≤m) b Q i)
  rw [←Abel.sumPart P crit,←Abel.sumPart P crit (reserve b r Q),
    ←Abel.sumPart P crit (reserve b m Q)]
  change b*(total L _+total R _)+(total L _+total R _)≤_+(total L _+total R _)
  rw [Nat.mul_add]
  omega

end
end Array101.Rill
#print axioms Array101.Rill.one