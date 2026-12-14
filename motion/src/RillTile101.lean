import RillRack101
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

def slot (T:List K) (k:Nat) (u:K):=block T (zone T k) (zone T k u)

def strip (T:List K) (k:Nat) (m:Nat):=block T (zone T k) m

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem size_axis (_kp:0<k) (c:k≤S.length+T.length) (x:K×K) :
    let l:=(S.length+T.length)/k+1
    tile T S k x∈box (List.range l) (List.range l) ∧
    (l*l)*(k*k)≤4*(S.length+T.length)^2:=by
  have w:=Nat.mul_div_le (S.length+T.length) k
  have r:((S.length+T.length)/k+1)*k≤2*(S.length+T.length):=by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ k]
    omega
  constructor
  · refine mem_box.mpr ⟨List.mem_range.mpr ?_,List.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_trans
        (cntCap T (fun y=>y<x.1)) (Nat.le_add_left ..)))
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_trans
      (cntCap S (below x)) (Nat.le_add_right ..)))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.pow_le_pow_left r 2) (Nat.le_of_eq ?_))
  · grind
  rw [Nat.mul_pow]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem listed (f:live t T w) (A:used t S w a) : t.length≤S.length*T.length:=by
  rw [←box_length]
  refine Abel.charge (f:=fun e=>(a e,(w e).1)) f.1
    (fun _ h=>mem_box.mpr ⟨(A _ h).1,f.2.2 _ h⟩) ?_
  intro e h g j eq
  have y:=(A _ h).2
  have z:=(A _ j).2
  have i:a e=a g:=congrArg Prod.fst eq
  have q:(w e).1=(w g).1:=congrArg Prod.snd eq
  unfold passes at y z
  rw [i,q] at y
  exact f.2.1 e h g j (Prod.ext q (y.symm.trans z))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem square (bound:k*k≤t.length) (kp:0<k) (f:live t T w) (A:used t S w a) :
    k≤S.length+T.length:=by
  have q:=Nat.le_trans bound (listed f A)
  by_cases m:k≤S.length
  · omega
  by_cases n:k≤T.length
  · omega
  have h:=Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge n) kp
  have u:=Nat.mul_le_mul_right T.length (Nat.le_of_not_ge m)
  omega

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem select_cell (kp:0<k) (bound:k≤S.length+T.length)
    (size:(S.length+T.length)^2≤2*d*t.length) (w:E→K×K) :
    ∃l:List E,l.Sublist t ∧ k*k≤(8*d)*l.length ∧ ∃z,∀e∈l,tile T S k (w e)=tile T S k z:=by
  let n:=S.length+T.length
  let u:=n/k+1
  let b:=box (List.range u) (List.range u)
  have np:0<n:=Nat.lt_of_lt_of_le kp bound
  have h:0<t.length:=Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos np) size)
  have c:count t (fun _=>True)=t.length:=by simp [count]
  obtain ⟨i,_,v⟩:=Abel.witness (l:=t) (b:=b) (P:=fun _=>True)
    (Q:=fun j e=>tile T S k (w e)=j)
    (fun e _ _=>⟨_,(size_axis kp bound (w e)).1,rfl⟩) (by rwa [c])
  let l:=block t (fun e=>tile T S k (w e)) i
  have q:t.length≤u*u*l.length:=by
    rw [c] at v
    unfold b at v
    rw [box_length,List.length_range] at v
    exact v
  have s:=Nat.le_trans size (Nat.mul_le_mul_left _ q)
  have j:=Nat.mul_le_mul_right (k*k) s
  have r:=Nat.mul_le_mul_left (2*d*l.length) (size_axis kp bound (0,0)).2
  have v:k*k≤8*d*l.length:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos np (n:=2))
    refine Nat.le_trans j (Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans r (Nat.le_of_eq ?_))) <;> simp only [u,n] <;> grind
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos (Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos kp kp) v))
  exact ⟨_,sub,v,w e,fun f g=>(select_in g).2.trans (select_in m).2.symm⟩

end
end Array101.Rill
#print axioms Array101.Rill.select_cell
