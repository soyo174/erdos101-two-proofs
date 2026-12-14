import ApertureJets101
namespace Array101.Spur
open Classical Lean.Grind Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntSplit selected)
noncomputable section
set_option maxHeartbeats 1100000
variable {V E K I:Type} [Field K] {s:List V} {t l:List E} {a b c:E→V}
  {x y:V→K} {R:K} {n d k M N:Nat} {r:List I} {u v w:I→K}
  {f g:E→I→K} {F G:V→I→K}

def dot : List I→ (I→K)→(I→K)→K
| [],_,_=>0
| i::r,f,g=>f i*g i+dot r f g

theorem dot_add (r q:List I) (u v:I→K):
    dot (r++q) u v=dot r u v+dot q u v:=by
  induction r with
  | nil=>rw [List.nil_append,dot];grind
  | cons j l ih=>rw [List.cons_append,dot,dot,ih];grind

theorem dot_symm (r:List I) (u v:I→K):dot r u v=dot r v u:=by
  induction r with
  | nil=>rfl
  | cons j l ih=>rw [dot,dot,ih];grind

theorem mix (r:List I) (w u v:I→K) (c:K):
    dot r (fun i=>u i-c*w i) v=dot r u v-c*dot r w v:=by
  induction r with
  | nil=>simp only [dot];grind
  | cons j l ih=>rw [dot,dot,dot,ih];grind

theorem sharp (g:dot r w v≠0):∃i∈r,w i≠0:=by
  induction r with
  | nil=>exact False.elim (g rfl)
  | cons a l ih=>
    by_cases q:w a=0
    · rw [dot,q] at g
      obtain ⟨i,k,t⟩:=ih (by grind)
      exact ⟨i,List.mem_cons_of_mem _ k,t⟩
    exact ⟨a,List.mem_cons_self ..,q⟩

theorem drop (q:dot r w v≠0):
    ∃r':List I,r'.length+1=r.length ∧
      ∃P:(I→K)→(I→K),∀u x:I→K,dot r w x=0→dot r u x=dot r' (P u) x:=by
  obtain ⟨i,h,y⟩:=sharp q
  obtain ⟨l,t,rfl⟩:=List.append_of_mem h
  let p (u:I→K) (j:I):=u j-u i*(w i)⁻¹*w j
  refine ⟨l++t,by simp [Nat.add_assoc],p,?_⟩
  intro u x b
  have a:=mix (l++i::t) w u x (u i*(w i)⁻¹)
  rw [b] at a
  have z:=Field.mul_inv_cancel y
  have m:p u i=0:=by unfold p;grind
  change dot (l++i::t) (p u) x = _ at a
  rw [dot_add l (i::t) (p u),dot,m] at a
  rw [dot_add l t]
  grind

def chain (r:List I) (f:E→I→K):List E→Prop
| []=>True
| e::l=>chain r f l ∧ ∃w:I→K,(∀x∈l,dot r w (f x)=0) ∧ dot r w (f e)≠0

theorem chain.cut {r':List I} (h:chain r f t)
    (p:∀w:I→K,∃u:I→K,∀e∈t,dot r w (f e)=dot r' u (f e)):chain r' f t:=by
  induction t with
  | nil=>trivial
  | cons a t ih=>
    obtain ⟨z,w,m,n⟩:=h
    obtain ⟨u,b⟩:=p w
    refine ⟨ih z ?_,u,fun e l=>?_,?_⟩
    · intro w
      obtain ⟨v,r⟩:=p w
      exact ⟨v,fun e l=>r e (List.mem_cons_of_mem _ l)⟩
    · rw [←b e (List.mem_cons_of_mem _ l),m _ l]
    rw [←b a (List.mem_cons_self ..)];exact n

theorem chain.size (g:chain r f t): t.length≤r.length:=by
  induction t generalizing r with
  | nil=>exact Nat.zero_le _
  | cons a t ih=>
    obtain ⟨z,w,m,n⟩:=g
    obtain ⟨q,k,P,j⟩:=drop n
    rw [List.length_cons,←k]
    exact Nat.succ_le_succ (ih (z.cut (r':=q) (fun g=>⟨P g,fun e h=>j g _ (m _ h)⟩)))

def Holds (r:List I) (f:E→I→K) (l t:List E):=
  ∀w:I→K,(∀e∈l,dot r w (f e)=0)→∀e∈t,dot r w (f e)=0

theorem find (r:List I) (f:E→I→K) (t:List E):
    ∃l:List E,l.Sublist t ∧ chain r f l ∧ Holds r f l t:=by
  induction t with
  | nil=>exact ⟨[],.refl _,by trivial,fun _ _ _ u=>by simp at u⟩
  | cons a t ih=>
    obtain ⟨l,q,z,h⟩:=ih
    by_cases a':Holds r f l (a::t)
    · exact ⟨l,q.cons _,z,a'⟩
    have n:∃w:I→K,(∀e∈l,dot r w (f e)=0) ∧ dot r w (f a)≠0:=by
      apply Classical.byContradiction;intro no
      apply a'
      intro w v e m
      rcases List.mem_cons.mp m with rfl|r
      · exact Classical.byContradiction (fun b=>no ⟨w,v,b⟩)
      exact h w v _ r
    refine ⟨a::l,q.cons_cons _,⟨z,n⟩,?_⟩
    intro w v e m
    rcases List.mem_cons.mp m with rfl|r
    · exact v _ (List.mem_cons_self ..)
    exact h w (fun e k=>v _ (List.mem_cons_of_mem _ k)) _ r

theorem basis (r:List I) (f:E→I→K) (t:List E):
    ∃l:List E,l.Sublist t ∧ l.length≤r.length ∧ Holds r f l t:=by
  obtain ⟨l,u,z,h⟩:=find r f t
  exact ⟨l,u,z.size,h⟩

end
end Array101.Spur
#print axioms Array101.Spur.basis
