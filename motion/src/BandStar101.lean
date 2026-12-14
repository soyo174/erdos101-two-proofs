import BandClean101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c : E → V} {u v : V → K}
  {n d k m : Nat}


def school (t : List E) (b : E → V) (n d : Nat) :=
  Hol.select t (fun e => n≤d*(block t b (b e)).length)

theorem attend (h : known s t b) (d : Nat) :
    d*(t.length-(school t b s.length d).length) ≤ s.length*s.length := by
  let p := fun i => s.length ≤ d*(block t b i).length
  let l := Hol.select t (fun e => ¬p (b e))
  have a : t.length-(school t b s.length d).length=l.length := by
    change t.length-count t (fun e => p (b e))=count t (fun e => ¬p (b e))
    rw [←cntSplit t (fun e => p (b e))];omega
  rw [a]
  have g : known s l b := fun _ h' => h _ (select_in h').1
  refine Nat.le_trans (Nat.mul_le_mul_left d (OrderCut.complete l g)) ?_
  rw [←total_const]
  refine total_le s _ s.length fun i _ => ?_
  by_cases em : block l b i=[]
  · rw [em];simp
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ em
  obtain ⟨r,q⟩ := select_in he
  have v : ¬p (b e) := (select_in r).2
  rw [q] at v
  have sub : l.Sublist t := List.filter_sublist
  exact Nat.le_trans (Nat.mul_le_mul_left d (sub.filter _).length_le) (Nat.le_of_lt (Nat.lt_of_not_ge v))

theorem scholar (h : known s t b) (size : s.length*s.length≤d*t.length) :
    s.length*s.length ≤ 2*d*(school t b s.length (2*d)).length := by
  have v := attend h (2*d)
  have sub : (school t b s.length (2*d)).Sublist t := List.filter_sublist
  have eq := Nat.mul_sub_left_distrib d t.length (school t b s.length (2*d)).length
  rw [Nat.mul_assoc] at v ⊢
  omega

theorem peak (h : known s t a) (size : s.length*s.length≤d*t.length)
    (np : 0<s.length) :
    ∃i:V, s.length≤d*(block t a i).length := by
  obtain ⟨i,_,m⟩ := Abel.maximum (fun i => (block t a i).length) np
  refine ⟨i,Nat.le_of_mul_le_mul_left ?_ np⟩
  rw [Nat.mul_left_comm]
  exact Nat.le_trans size (Nat.mul_le_mul_left _
    (Nat.le_trans (OrderCut.complete t h) (total_le _ _ _ m)))

theorem star (z : Sides s t a b c u v) (size : s.length*s.length≤d*t.length)
    (np : 0<s.length) :
    ∃l : List E,l.Sublist t ∧ s.length*s.length≤(2*d)*(2*d)*l.length ∧
    ∃i∈s, ∀e∈l, ∃f∈t, a f=i ∧ b f=b e := by
  let L := school t b s.length (2*d)
  have h : L.Sublist t := List.filter_sublist
  obtain ⟨i,p⟩ := peak (a:=a) (fun _ he => z.atA _ (h.subset he)) (scholar z.atB size) np
  let T := block L a i
  have st : T.Sublist t := OrderCut.sub.trans h
  let B := bank T b
  have len : T.length≤B.length := by
    refine Abel.charge (f:=b) (z.nd.sublist st) (fun _ h => owns h b) ?_
    intro e he f hf
    exact z.ab e (st.subset he) f (st.subset hf) ((select_in he).2.trans (select_in hf).2.symm)
  have ip : i∈s := by
    obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np p))
    have r := z.atA e (st.subset he)
    rwa [(select_in he).2] at r
  let l := Hol.select t (fun e => b e∈B)
  refine ⟨l,List.filter_sublist,?_,i,ip,?_⟩
  · have q : B.length*s.length ≤ 2*d*l.length := by
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (prepaid (OrderCut.nodup T b) l b))
      rw [←total_flat,←total_const]
      refine total_mono B fun j hj => ?_
      obtain ⟨f,hf,rfl⟩ := bank_in.mp hj
      refine Nat.le_trans (select_in (select_in hf).1).2 (Nat.mul_le_mul_left _ ?_)
      refine ((z.nd.sublist (OrderCut.sub (u:=b f)))).length_le_of_subset ?_
      intro e he
      obtain ⟨et,be⟩ := select_in he
      exact picked.mpr ⟨picked.mpr ⟨et,be.symm ▸ owns hf b⟩,be⟩
    have r := Nat.le_trans p (Nat.mul_le_mul_left _ len)
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ r) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ q)
  intro e he
  obtain ⟨f,hf,eq⟩ := bank_in.mp (select_in he).2
  exact ⟨f,st.subset hf,(select_in hf).2,eq⟩
end
end Array101.Band
#print axioms Array101.Band.star