import RillShell101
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

theorem dyadic (bp:0<b) (np:P.Nodup) (nf:F.Nodup)
    (e:total P (fun i=>(Q i)^2)≤d*n^2)
    (pin:∀p∈P,52*b^3*Q p≤n) (z:0<n)
    (hi:∀L∈F,W L≤m):
    b*total P (drain F b W Q)≤2*total F W*((d+217)*n)+total P (reserve b m Q):=by
  induction m using Nat.strongRecOn generalizing F with
  | ind m ih=>
    by_cases zero:m=0
    · have free:total P (drain F b W Q)≤0:=by
        refine Nat.le_trans (total_le _ _ 0 ?_) (by simp)
        intro p _
        have h:=drain_le hi b Q p
        simpa [unitFee,zero] using h
      simp [Nat.eq_zero_of_le_zero free]
    let J:=fun i=>m≤2*W i
    let L:=Hol.select F J
    let R:=Hol.select F (fun i=>¬J i)
    have l:L.Sublist F:=List.filter_sublist
    have r:R.Sublist F:=List.filter_sublist
    have big:=one (W:=W) bp np (nf.sublist l) e pin z (fun i h=>hi _ (l.subset h))
      (fun _ h=>(select_in h).2) (show 2*(m/2)≤m by omega)
    have small:=ih (m/2) (by omega) (nf.sublist r)
      (fun i h=>by have j:¬m≤2*W i:=(select_in h).2; omega)
    have split:total P (drain F b W Q)=total P (drain L b W Q)+total P (drain R b W Q):=by
      rw [←total_plus]
      exact congrArg List.sum <| List.map_congr_left (fun p _=> (Abel.sumPart F J (meter b W Q p)).symm)
    rw [split,Nat.mul_add,←Abel.sumPart F J W]
    rw [Nat.mul_add,Nat.add_mul]
    unfold L R at *
    omega

theorem weighted (bp:0<b) (np:P.Nodup) (nf:F.Nodup)
    (e:total P (fun i=>(Q i)^2)≤d*n^2)
    (pin:∀p∈P,52*b^3*Q p≤n) (z:0<n) (w:total F W≤n) :
    b*total P (drain F b W Q)≤(14*d+434)*n^2:=by
  have mono (L) (h:L∈F):W L≤n:= by
    obtain ⟨l,r,m⟩:= List.append_of_mem h
    have x:=w
    rw [m] at x
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at x
    omega
  have q:=dyadic bp np nf e pin z mono
  have f:total P (reserve b n Q)≤12*(d*n^2):=by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 12 e)
    rw [←total_const]
    apply total_mono
    intro p _
    unfold reserve
    rw [Nat.pow_two,←Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left ..)
  refine Nat.le_trans q (Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 w)) f) ?_)
  exact Nat.le_of_eq (by grind)

end
end Array101.Rill
#print axioms Array101.Rill.weighted