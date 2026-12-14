import SailLight101
namespace Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}

theorem choose_one (r:K) (f:E→H) (menu:H→List K) (value:E→K)
    (tp:0<t.length) (live:∀e∈t,value e∈menu (f e))
    (small:∀e∈t,(menu (f e)).length≤B) :
    ∃l : List E,l.Sublist t ∧ t.length≤B*l.length ∧
      ∃g:H→K,∀e∈l,value e=g (f e) := by
  let g := fun (i:Nat) z => ((menu z)[i]?).getD r
  let P := fun i e => value e=g i (f e)
  have ok : ∀e∈t,True→ ∃i∈List.range B,P i e := by
    intro e he _
    let x := menu (f e)
    have h : x.idxOf (value e)<x.length := List.idxOf_lt_length_of_mem (live _ he)
    refine ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le h (small _ he)),?_⟩
    change value e=(x[x.idxOf (value e)]?).getD r
    rw [List.getElem?_eq_getElem h,List.getElem_idxOf h]
    rfl
  have tr : count t (fun _=>True)=t.length := by simp [count]
  obtain ⟨i,_,s⟩ := Abel.witness ok (by rwa [tr])
  rw [tr,List.length_range] at s
  exact ⟨_,List.filter_sublist,s,g i,fun _ h=>(select_in h).2⟩

def toll (d B:Nat) := 2*d*B*(6*ceiling d)
def reads (t:List E) (a c j:E→V) (x:V→K) :=
  ∀e∈t,∀f∈t,j e=j f → x (c e)=x (c f) → x (a e)=x (a f)
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]
variable [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]

theorem Tower.short (z:Tower s t a b c x y d m h) (g:Plot t a b c j x y w)
    (q:quiet t w (ceiling d) s.length) (pitch:d*m/h≤B) :
    ∃l:List E,l.Sublist t ∧ s.length^2≤toll d B*l.length ∧ reads l a c j x := by
  obtain ⟨L,v,den,low⟩ := z.light g q
  have lp := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos z.np) den)
  obtain ⟨T,p,size,G,α⟩ := choose_one 0 (fun e=>x (c e)) (shelf t c x y) (fun e=>y (c e)) lp
    (fun _ he=>shelved (v.subset he) rfl)
    (fun _ _=>Nat.le_trans (shelf_bound z.θ.three z.heights.three z.hp _) pitch)
  let menu := fun u => Hol.select (lines t a b x y) (Rail.passes u)
  have pay (e) (he:e∈T) : sky x y (a e)∈menu (w e) := by
    have i := v.subset (p.subset he)
    exact selected.mpr ⟨Abel.mem_tidy.mpr (List.mem_append_left _
      (owns i (fun e=>sky x y (a e)))),g.one e i⟩
  obtain ⟨U,r,cut,F,β⟩ := choose_one (0,0) w menu (fun e=>sky x y (a e))
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le lp size)) pay
    (fun e he=>Nat.le_of_lt (low _ (p.subset he)))
  have u := r.trans (p.trans v)
  refine ⟨U,u,?_,?_⟩
  · unfold toll
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans den (Nat.mul_le_mul_left _ (Nat.le_trans size (Nat.mul_le_mul_left _ cut)))
  intro e he f hf eq cf
  have s : sky x y (c e)=sky x y (c f) :=
    Prod.ext cf ((α e (r.subset he)).trans
      ((congrArg G cf).trans (α f (r.subset hf)).symm))
  have i := equal_point g.three g.four g.cj (u.subset he) (u.subset hf) s (congrArg (sky x y) eq)
  exact congrArg Prod.fst ((β e he).trans ((congrArg F i).trans (β f hf).symm))

end
end Array101.Sail
#print axioms Array101.Sail.Tower.short