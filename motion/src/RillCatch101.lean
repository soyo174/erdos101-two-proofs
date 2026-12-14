import RillCore101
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

def free (l:List E) (f:E→K):=∀e∈l,∀g∈l,f e=f g→e=g

theorem one_each (t:List E) (u:E→K) :
    ∃l:List E,l.Sublist t ∧ free l u ∧ ∀e∈t,u e∈bank l u:=by
  induction t with
  | nil=>exact ⟨[],List.Sublist.refl _,by simp [free],by simp⟩
  | cons e t ih=>
    obtain ⟨l,g,f,c⟩:=ih
    by_cases h:u e∈bank l u
    · exact ⟨l,g.cons _,f,by simp only [List.mem_cons];grind⟩
    refine ⟨e::l,g.cons_cons _,?_,?_⟩
    · intro w hw v hv eq
      rcases List.mem_cons.mp hw with rfl|i
      · rcases List.mem_cons.mp hv with rfl|j
        · rfl
        exact False.elim (h (bank_in.mpr ⟨_,j,eq.symm⟩))
      rcases List.mem_cons.mp hv with rfl|j
      · exact False.elim (h (bank_in.mpr ⟨_,i,eq⟩))
      exact f _ i _ j eq
    intro j hj
    rcases List.mem_cons.mp hj with rfl|p
    · exact bank_in.mpr ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨z,m,k⟩:=bank_in.mp (c _ p)
    exact bank_in.mpr ⟨_,List.mem_cons_of_mem _ m,k⟩

theorem remit {f:E→K} (dt:t.Nodup) (i:l.Sublist t)
    (cov:∀e∈l,f e∈bank r f) (q:∀p,I*(block t f p).length≤h) :
    I*l.length ≤ r.length*h:=by
  have d:=Nat.mul_le_mul_left I (OrderCut.complete l cov)
  rw [←total_const] at d
  refine Nat.le_trans d (Nat.le_trans (total_le _ _ h ?_) (Nat.mul_le_mul_right _ ?_))
  · intro p _
    refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (q p)
    refine (dt.sublist (sub.trans i)).length_le_of_subset ?_
    exact fun e he=>picked.mpr ⟨i.subset (select_in he).1,(select_in he).2⟩
  exact Nat.le_trans (Abel.shorter (r.map f)) (Nat.le_of_eq (List.length_map _))

def people (t:List E) (a b c:E→V) (x y:V→K) :=
  Abel.tidy (cols t a (sky x y) ++ cols t b (sky x y) ++ cols t c (sky x y))

def calendar (t:List E) (j:E→V) (y:V→K) := cols t j y

def gross (t:List E) (a b c j:E→V) (x y:V→K) :=
  (people t a b c x y).length + (calendar t j y).length

theorem Track.size (z:Track s t a b c j x y w d m):
    gross t a b c j x y*m≤(4*rent d)*s.length:=by
  have g:=(Abel.shorter (cols t a (sky x y) ++ cols t b (sky x y) ++ cols t c (sky x y)))
  simp only [List.length_append] at g
  have d:(calendar t j y).length≤(cols t j (sky x y)).length:=by
    refine Nat.le_trans (bank_small (s:=(cols t j (sky x y)).map Prod.snd) ?_) (Nat.le_of_eq (List.length_map _))
    exact fun e h=>List.mem_map.mpr ⟨_,bank_in.mpr ⟨_,h,rfl⟩,rfl⟩
  unfold gross people
  rw [Nat.add_mul]
  have p:=Nat.mul_le_mul_right m g
  have r:=Nat.mul_le_mul_right m d
  rw [Nat.add_mul,Nat.add_mul] at p
  have i:=z.one.thin
  have k:=z.two.thin
  have v:=z.three.thin
  have q:=z.four.thin
  rw [Nat.mul_assoc 4]
  omega

def rate (d:Nat) := (4*rent d)^2*(peak d*2)*(toll (span d))^2

theorem Track.sieve (z:Track s t a b c j x y w d m) (dt:t.Nodup)
    (sp:0<s.length) (i:l.Sublist t) (big:t.length≤2*l.length)
    (small:∀p,I*(block t w p).length≤s.length^2) (ip:N*(peak d*2)≤I) :
    ∃r:List E,r.Sublist l ∧ free r w ∧ N≤r.length ∧ gross t a b c j x y^2≤rate d*r.length:=by
  obtain ⟨r,u,f,v⟩:=one_each l w
  refine ⟨_,u,f,?_,?_⟩
  · have h:=remit dt i v small
    have q:=Nat.le_trans z.den (Nat.mul_le_mul_left _ big)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos sp (n:=2))
    rw [Nat.pow_two] at h ⊢
    refine Nat.le_trans (Nat.mul_le_mul_left N q) (Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans (Nat.mul_le_mul_right l.length ip) h))
    grind
  have low:=remit dt i v (I:=1) (fun p=>by rw [Nat.one_mul]; exact z.limit p)
  rw [Nat.one_mul] at low
  have q:=Nat.le_trans z.den (Nat.mul_le_mul_left _ (Nat.le_trans big (Nat.mul_le_mul_left 2 low)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos z.mp (n:=2))
  rw [←Nat.mul_pow]
  refine Nat.le_trans (Nat.pow_le_pow_left z.size 2) ?_
  rw [Nat.mul_pow,Nat.pow_two s.length]
  refine Nat.le_trans (Nat.mul_le_mul_left _ q) (Nat.le_of_eq ?_)
  unfold rate
  grind

end
end Array101.Rill
#print axioms Array101.Rill.Track.sieve
