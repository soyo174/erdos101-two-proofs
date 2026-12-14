import SailCourses101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

theorem Tower.ticket (z:Tower s t a b c x y d m h) (g:Plot t a b c j x y w)
    (he:e∈t) (good:m^3*h≤2*d^6*(fleet t a b c x y X e).length) :
    ∃α β γ,paid t x y a b c (shelf t a x y X) (d*m/h) (2*rate d) e α β γ := by
  obtain ⟨p,hp⟩:=List.exists_mem_of_length_pos (Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos z.mp) z.hp) good))
  have cp:=cargo z.colour he hp
  have r:=g.ab _ cp.right
  have u:=g.ac _ cp.right
  have v:=g.bc _ cp.right
  have k:x (c p.2)=x (c e):=(congrArg Prod.fst cp.meet).symm.trans cp.cx
  rw [cp.gx] at r
  rw [cp.gx,k] at u
  rw [k] at v
  obtain ⟨R,S,i⟩:=coeff _ _ _ (g.ab _ he) (g.ac _ he) (g.bc _ he)
  obtain ⟨T,U,o⟩:=coeff _ _ _ r u v
  have q:=z.assemble g he _ hp i o
  have sz:=z.plenty he good
  refine ⟨_,_,_,?_,q.courseA.gain z.pitch sz,q.courseB.gain z.pitch sz,q.courseC.gain z.pitch sz⟩
  have := i.tilt
  have := i.unit
  have := Field.mul_inv_cancel o.left
  exact ⟨by grind,by grind,by grind⟩

def price (d:Nat) := 2*d^4*(menuFee (2*rate d))^3

variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem Tower.tall (z:Tower s t a b c x y d m h) (g:Plot t a b c j x y w)
    (wide:6*(2*rate d)≤d*m/h) :
    ∃l:List E,l.Sublist t ∧ s.length^2≤price d*l.length ∧ led l a b c x := by
  obtain ⟨X,L,r,hi,ok⟩:=z.gate
  have dp:0<2*rate d := by unfold rate;exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos z.dp))
  have lp:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos z.np) hi)
  obtain ⟨M,v,den,q⟩:=use_pay z lp dp wide (shelf_bound z.θ.one z.heights.one z.hp X)
    (fun e h=>z.ticket g (r.subset h) (ok _ h))
  refine ⟨M,v.trans r,?_,q⟩
  unfold price
  rw [Nat.mul_assoc]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ den)

def due (d:Nat) := price d + toll d (6*(2*rate d))
def totalDue (d:Nat) := due (tax (tax d))

theorem Ready.compass (r:Ready s t a b c) (g:Plot t a b c j x y w)
    (i:Latin t a b c x) (np:0<s.length) (dp:0<d) (den:s.length^2≤d*t.length)
    (cold:quiet t w (ceiling (tax (tax d))) s.length) :
    ∃l:List E,l.Sublist t ∧ s.length^2≤totalDue d*l.length ∧
      (reads l a c j x ∨ led l a b c x) := by
  obtain ⟨L,q,m,h,z⟩:=toll_two r i (g.full i) np dp den
  let k:=tax (tax d)
  by_cases u:6*(2*rate k)≤k*m/h
  · obtain ⟨P,p,hi,led⟩:=z.tall (g.cut q) u
    exact ⟨P,p.trans q,Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),.inr led⟩
  have low:quiet L w (ceiling k) s.length :=fun v =>
    Nat.le_trans (Nat.mul_le_mul_left _ (q.filter _).length_le) (cold v)
  obtain ⟨P,p,hi,read⟩:=z.short (g.cut q) low (Nat.le_of_lt (Nat.lt_of_not_ge u))
  exact ⟨P,p.trans q,Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),.inl read⟩

end
end Array101.Sail
#print axioms Array101.Sail.Tower.tall
#print axioms Array101.Sail.Ready.compass