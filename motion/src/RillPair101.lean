import RillMeter101
namespace Array101.Rill
open Array101.Rail
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}

variable {z:K×K}

def Trim (k h:Nat) (s:List V) (t:List E) (P:E→Prop):=
  ∀l:List E, l.Sublist t → (∀e∈l,¬P e) → k*l.length ≤ h*s.length^2

theorem Trim.join {P Q:E→Prop} (p:Trim k h s t P) (q:Trim k m s t Q) :
    Trim k (h+m) s t (fun e=>P e ∧ Q e) := by
  intro l i z
  have g:=p _ ((show (select l (fun e=>¬P e)).Sublist l from List.filter_sublist).trans i)
    (fun _ h=>(select_in h).2)
  have j:=q _ ((show (select l P).Sublist l from List.filter_sublist).trans i)
    (fun _ h f=>z _ (select_in h).1 ⟨(select_in h).2,f⟩)
  rw [←cntSplit l P,Nat.mul_add,Nat.add_mul,Nat.add_comm]
  exact Nat.add_le_add g j

theorem Trim.keep {P:E→Prop} (p:Trim k h s t P) (sz:s.length*s.length≤d*t.length)
    (kp:0<k) (r:2*d*h≤k) :
    ∃l:List E,l.Sublist t ∧ (∀e∈l,P e) ∧ s.length*s.length≤2*d*l.length:=by
  have g:=p _ (show (select t (fun e=>¬P e)).Sublist t from List.filter_sublist)
    (fun _ h=>(select_in h).2)
  have j:=Nat.le_trans (Nat.mul_le_mul_left (2*d) g)
    (Nat.le_trans (Nat.le_of_eq (by rw [←Nat.mul_assoc]))
      (Nat.mul_le_mul_right (s.length^2) r))
  refine ⟨select t P,List.filter_sublist,fun _ h=>(select_in h).2,?_⟩
  have h:=Nat.mul_le_mul_left (2*k) sz
  rw [←cntSplit t P] at h
  rw [Nat.pow_two] at j
  change 2*k*(s.length*s.length)≤2*k*(d*((select t P).length+(select t (fun i=>¬P i)).length)) at h
  rw [Nat.mul_assoc,Nat.mul_assoc 2 k, Nat.mul_add, Nat.mul_add k, Nat.mul_add 2] at h
  rw [Nat.mul_assoc, Nat.mul_left_comm d] at j
  apply Nat.le_of_mul_le_mul_left _ kp
  rw [Nat.mul_assoc 2, Nat.mul_left_comm k 2]
  omega

variable [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem shave (kp:0<k) (ds:s.Nodup) (sp:0<s.length)
    (r:Ready s t a b c) (A:trace t a x y w) (B:trace t b x y w) (C:trace t c x y w)
    (ab:wide t a b x) (bc:wide t b c x)
    (sz:∀p,price k*(block t w p).length≤s.length^2) :
    Trim k 450 s t (near s t a b x y w k) := by
  intro l i u
  let P:=bank t w
  let Q:=clip s t b c x y w k
  have np:P.Nodup:=OrderCut.nodup t w
  have pay:=bill ds ab A B np
  have mid:=bill ds bc B C np
  have eq:total P (fun p=>(Q p)^2)≤1*s.length^2:=by
    rw [Nat.one_mul]
    refine Nat.le_trans (total_mono _ ?_) mid
    intro p _
    unfold Q clip
    dsimp only
    split
    · rw [Nat.pow_two]
      exact Nat.mul_le_mul (Nat.min_le_left ..) (Nat.min_le_right ..)
    simp
  have pin:∀p∈P,52*k^3*Q p≤s.length:=by
    intro p _
    unfold Q clip
    dsimp only
    split
    · assumption
    simp
  have fee:=weighted kp np (OrderCut.nodup s (sky x y)) eq pin sp
    (show total (bank s (sky x y)) (cost s x y)≤s.length from Nat.le_of_eq (bills _ _))
  have cap:=OrderCut.complete (s:=P) (z:=w) l (fun _ h=>bank_in.mpr ⟨_,i.subset h,rfl⟩)
  refine Nat.le_trans (Nat.mul_le_mul_left _ cap) ?_
  have H:=total_mono P (fun p _=>receipts kp r A sz i u p)
  rw [total_plus,total_plus,total_const,total_const] at H
  refine Nat.le_trans H (Nat.le_trans (Nat.add_le_add (Nat.add_le_add pay mid) fee) ?_)
  omega

end
end Array101.Rill
#print axioms Array101.Rill.shave
#print axioms Array101.Rill.Trim.keep
