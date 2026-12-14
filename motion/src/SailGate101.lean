import SailHarbor101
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

def origin (a b:E→V) (x:V→K) (e:E) := (x (a e),x (b e))
def fleet (t:List E) (a b c:E→V) (x y:V→K) (X:K) (e:E) :=
  block (berth t a c x y X) (fun z=>origin a b x z.1) (origin a b x e)

theorem Tower.gate (z:Tower s t a b c x y d m h) :
    ∃X:K,∃l:List E,l.Sublist t ∧ s.length^2≤2*d^4*l.length ∧
      ∀e∈l,m^3*h≤2*d^6*(fleet t a b c x y X e).length := by
  obtain ⟨X,ok⟩:=z.anchor
  let F := berth t a c x y X
  let Z := fun p:E×E=>origin a b x p.1
  let rich := fun e=>m^3*h≤2*d^6*(fleet t a b c x y X e).length
  let P := Hol.select F (fun p=>rich p.1)
  let R := Hol.select F (fun p=>¬rich p.1)
  let L := Hol.select t rich
  let B := box (cols t a x) (cols t b x)
  have lo : 2*d^6*R.length≤B.length*(m^3*h) := by
    have add : R.length≤total B (fun y=>(block R Z y).length) := by
      refine OrderCut.complete _ ?_
      intro p hp
      have i := (alongside.mp (select_in hp).1).1
      exact mem_box.mpr ⟨owns i (fun e=>x (a e)),owns i (fun e=>x (b e))⟩
    refine Nat.le_trans (Nat.mul_le_mul_left _ add) ?_
    rw [← total_const]
    apply total_le
    intro y₁ _
    by_cases em : block R Z y₁=[]
    · rw [em];simp
    obtain ⟨p,hp⟩:=List.exists_mem_of_ne_nil _ em
    obtain ⟨i,r⟩:=select_in hp
    have v : 2*d^6*(fleet t a b c x y X p.1).length<m^3*h := Nat.lt_of_not_ge (select_in i).2
    have sub:R.Sublist F:=List.filter_sublist
    rw [←r]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (sub.filter _).length_le) (Nat.le_of_lt v)
  have small:2*d^4*R.length≤s.length^2*(m*h) := by
    have fee:B.length*m^2≤d^2*s.length^2 := by
      unfold B
      rw [box_length]
      exact Nat.le_trans (Nat.le_of_eq (by grind))
        (Nat.le_trans (Nat.mul_le_mul z.θ.one.thin z.θ.two.thin) (Nat.le_of_eq (by grind)))
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos z.dp (n:=2))
    exact Nat.le_trans (Nat.le_of_eq (by grind))
      (Nat.le_trans lo (Nat.le_trans (Nat.le_of_eq (by grind))
        (Nat.le_trans (Nat.mul_le_mul_right (m*h) fee) (Nat.le_of_eq (by grind)))))
  have high:P.length≤L.length*(m*h) := by
    have sub:P.Sublist F:=List.filter_sublist
    have live (p:E×E) (i:p∈P):p.1∈L:= by
      obtain ⟨e,r⟩:=select_in i
      exact selected.mpr ⟨(alongside.mp e).1,r⟩
    refine Nat.le_trans (OrderCut.complete _ (z:=Prod.fst) live) (total_le _ _ _ ?_)
    intro e _
    exact Nat.le_trans (sub.filter _).length_le (z.capacity X e)
  refine ⟨X,L,List.filter_sublist,?_,fun _ h=>(select_in h).2⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos z.mp z.hp)
  have eq:P.length+R.length=(berth t a c x y X).length := cntSplit F (fun p=>rich p.1)
  rw [←eq,Nat.mul_add] at ok
  rw [Nat.mul_assoc] at small
  have w:s.length^2*(m*h)≤2*(d^4*P.length) := by omega
  exact Nat.le_trans w (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high))
      (Nat.le_of_eq (by grind)))

end
end Array101.Sail
#print axioms Array101.Sail.Tower.gate