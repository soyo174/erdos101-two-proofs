import FoilRank101
namespace Array101.Foil
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

omit [Field K] in
theorem seat (z:Ready s t a b c) (size : s.length*s.length≤d*t.length)
    (np : 0<s.length) :
    ∃l : List E,l.Sublist t ∧ s.length*s.length≤(2*d)*(2*d)*l.length ∧
    ∃e∈t,∀g∈l, ∃f∈t, a f=a e ∧ b f=b g := by
  have h:Sides s t a b c (fun _=>0:V→Nat) (fun _=>0:V→Nat):=
    ⟨z.nd,z.ka,z.kb,z.kc,z.ab,z.ac,z.bc,fun _ _ _ _ _=>Iff.rfl⟩
  obtain ⟨l,sl,big,i,_,co⟩:=star h size np
  obtain ⟨e,g⟩:=List.exists_mem_of_length_pos
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos np np) big))
  obtain ⟨f,u,eq,_⟩:=co e g
  exact ⟨l,sl,big,f,u,eq.symm ▸ co⟩

def dues : Nat → Nat → Nat
  | 0,d => d
  | n+1,d => dues n (2*(2*d)*(2*(2*d)))

theorem paid (n d:Nat) : d≤dues n d := by
  induction n generalizing d with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [dues]
    apply Nat.le_trans _ (ih _)
    by_cases h:d=0
    · simp [h]
    exact Nat.le_trans (by omega : d≤2*(2*d)) (Nat.le_mul_of_pos_right _ (by omega))

def wall (t:List E) (a b:E→V) (p:V→V→Prop):=
  ∀e∈t,∀f∈t,p (a e) (b f)

theorem block_out (n:Nat) (z:Ready s t a b c) (size:s.length*s.length≤d*t.length)
    (np:0<s.length) (T:Panel V K) (h:T.length=n)
    (pass:∀e∈t,cost (a e) (b e) T=0) :
    ∃l:List E,l.Sublist t ∧ s.length*s.length≤dues n d*l.length ∧
     wall l a b (fun i j=>cost i j T=0) := by
  induction n generalizing d t T with
  | zero =>
    have := List.eq_nil_of_length_eq_zero h
    subst T
    exact ⟨t,List.Sublist.refl _,size,fun _ _ _ _=>rfl⟩
  | succ n ih =>
    let test:=fun e=>∀f∈t,cost (a e) (b f) T=0
    let P:= Hol.select t test
    let B:= Hol.select t (fun e=>¬test e)
    have ps:P.Sublist t:=List.filter_sublist
    have bs:B.Sublist t:=List.filter_sublist
    have spl:P.length+B.length=t.length:=cntSplit t test
    by_cases yes:t.length≤2*P.length
    · have r:s.length*s.length≤2*d*P.length:=
        Nat.le_trans size (Nat.le_trans (Nat.mul_le_mul_left _ yes) (Nat.le_of_eq (by grind)))
      have inc:2*d≤dues (n+1) d:=by
        rw [dues]
        refine Nat.le_trans ?_ (paid n _)
        by_cases h:d=0
        · simp [h]
        exact Nat.le_trans (by omega : 2*d≤2*(2*d)) (Nat.le_mul_of_pos_right _ (by omega))
      exact ⟨P,ps,Nat.le_trans r (Nat.mul_le_mul_right _ inc),
        fun _ g _ j=>(select_in g).2 _ (ps.subset j)⟩
    have r:s.length*s.length≤2*d*B.length:=
      Nat.le_trans size (Nat.le_trans (Nat.mul_le_mul_left _ (by omega:t.length≤2*B.length))
        (Nat.le_of_eq (by grind)))
    obtain ⟨U,us,big,e,bad,q⟩:=seat (z.cut bs) r np
    have off:¬test e:=(select_in bad).2
    unfold test at off
    obtain ⟨f,ex⟩:=Classical.not_forall.mp off
    obtain ⟨_,miss⟩:=Classical.not_imp.mp ex
    obtain ⟨A,ea,costs⟩:=step miss
    have kernel (i:V) (g:E) (hg:g∈U) : cost i (b g) T=0 ↔ cost i (b g) A=0:=by
      apply costs
      obtain ⟨j,w,toe,tog⟩:=q g hg
      rw [←toe,←tog]
      exact pass _ (bs.subset w)
    have uv:=us.trans bs
    obtain ⟨l,lh,dens,y⟩:=ih (z.cut uv) big A (by omega)
      (fun g hg=>(kernel _ _ hg).mp (pass _ (uv.subset hg)))
    exact ⟨l,lh.trans uv,dens,fun i hi j hj=>(kernel _ _ (lh.subset hj)).mpr (y i hi j hj)⟩

end
end Array101.Foil
#print axioms Array101.Foil.block_out