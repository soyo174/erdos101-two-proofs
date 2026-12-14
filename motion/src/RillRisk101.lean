import RillTick101
namespace Array101.Rill
open Array101.Rail Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S P F L:List (K×K)} {p q z:K×K} {b n d H M k m w r R A B:Nat}
  {W Q:K×K→Nat}
variable {E: Type} {t l:List E} {a b c w:E→K×K} {T:List K} {u v:K} {i j e:E}

def danger (S:List (K×K)) (T:List K) (k:Nat) (w a:E→K×K) (e:E) :=
  count S (risk T k (w e).1 (a e))

def live (t:List E) (T:List K) (w:E→K×K) :=
  t.Nodup ∧ free t w ∧ ∀e∈t,(w e).1∈T

def used (t:List E) (S:List (K×K)) (w a:E→K×K) :=
  ∀e∈t,a e∈S ∧ passes (w e) (a e)

theorem risky (kp:0<k) (nt:T.Nodup) (h:live t T w) (hs:used t S w a) (p q:K×K) :
    count t (fun e=>risk T k (w e).1 (a e) q ∧ a e=p)≤k:=by
  let m:=zone T k (joint p q)
  refine Nat.le_trans ?_ (zone_size kp nt m)
  refine Abel.charge (f:=fun e=>(w e).1) (h.1.sublist List.filter_sublist) ?_ ?_
  · intro e i
    obtain ⟨r,⟨_,v⟩,g⟩:=select_in i
    rw [g] at v
    exact selected.mpr ⟨h.2.2 _ r,v.symm⟩
  intro e he f hf eq
  obtain ⟨r,_,v⟩:=select_in he
  obtain ⟨u,_,g⟩:=select_in hf
  refine h.2.1 _ r _ u (Prod.ext eq ?_)
  have y:=(hs _ r).2
  have z:=(hs _ u).2
  unfold passes at y z
  rw [v,eq] at y
  rw [g] at z
  exact y.symm.trans z

theorem threats (kp:0<k) (nt:T.Nodup) (h:live t T w) (hs:used t S w a) :
    total t (danger S T k w a) ≤ S.length^2*k:=by
  have e:total t (danger S T k w a)=total S (fun q=>count t (fun e=>risk T k (w e).1 (a e) q)):=by
    change total t (fun e=>danger S T k w a e)=_
    simp only [danger,count_total]
    exact total_flip t S (fun e q=>yes (risk T k (w e).1 (a e) q))
  rw [e,Nat.pow_two,Nat.mul_assoc]
  apply total_le
  intro q _
  refine Nat.le_trans (Hol.cover S t a _ (fun _ r=>(hs _ r).1)) ?_
  exact total_le _ _ _ (fun p _=>risky kp nt h hs p q)

theorem fair (kp:0<k) (nt:T.Nodup) (h:live t T w) (hs:used t S w a) (n:Nat):
    Trim n 1 S t (fun e=>danger S T k w a e≤n*k):=by
  intro l i z
  have low : total l (fun _=>n*k)≤ total l (danger S T k w a):=
    total_mono _ (fun _ v=>Nat.le_of_not_ge (z _ v))
  rw [total_flat] at low
  have g:=Nat.le_trans low (Nat.le_trans (total_sub i _) (threats kp nt h hs))
  rw [←Nat.mul_assoc,Nat.mul_comm l.length] at g
  rw [Nat.one_mul]
  exact Nat.le_of_mul_le_mul_right g kp

theorem trim (kp:0<k) (nt:T.Nodup) (h:live t T w)
    (A:used t S w a) (B:used t S w b) (C:used t S w c)
    (den:(S.length+T.length)^2≤d*t.length) :
    ∃l:List E,l.Sublist t ∧ (S.length+T.length)^2≤2*d*l.length ∧ ∀e∈l,
      danger S T k w a e≤6*d*k ∧ danger S T k w b e≤6*d*k ∧ danger S T k w c e≤6*d*k:=by
  have z:=(fair kp nt h A (6*d)).join ((fair kp nt h B (6*d)).join (fair kp nt h C (6*d)))
  let f:=fun e=>danger S T k w a e≤6*d*k ∧ danger S T k w b e≤6*d*k ∧ danger S T k w c e≤6*d*k
  have q:=z (select t (fun e=>¬f e)) List.filter_sublist (fun _ h=>(select_in h).2)
  have b:=Nat.pow_le_pow_left (Nat.le_add_right S.length T.length) 2
  have r:6*d*count t (fun e=>¬f e)≤3*(d*t.length):=
    Nat.le_trans q (Nat.mul_le_mul_left 3 (Nat.le_trans b den))
  rw [Nat.mul_assoc,←Nat.mul_assoc 3,Nat.mul_comm (3*d)] at r
  have f':2*d*count t (fun e=>¬f e)≤d*t.length:=by
    apply Nat.le_of_mul_le_mul_left _ (by decide:0<3)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans r (Nat.le_of_eq ?_)) <;> grind
  refine ⟨select t f,List.filter_sublist,?_,fun _ h=>(select_in h).2⟩
  change _ ≤2*d*count t f
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc,←cntSplit t f,Nat.mul_add] at f'
  rw [←cntSplit t f,Nat.mul_add] at den
  omega

end
end Array101.Rill
#print axioms Array101.Rill.trim
