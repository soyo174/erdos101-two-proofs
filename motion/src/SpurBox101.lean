import SpurRank101
namespace Array101.Spur
open Classical Lean.Grind Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntSplit selected)
noncomputable section
set_option maxHeartbeats 1100000
variable {V E K I:Type} [Field K] {s:List V} {t l:List E} {a b c:E→V}
  {x y:V→K} {R:K} {n d k M N:Nat} {r:List I} {u v w:I→K}
  {f g:E→I→K} {F G:V→I→K}

def cost:Nat→Nat→Nat
| 0,d=>d
| n+1,d=>2*d+cost n (2*(2*d)*(2*(2*d)))

theorem slice (z:Sail.Ready s t a b c) (size:s.length*s.length≤d*t.length)
    (np:0<s.length) (dim:r.length=n)
    (onRow:∀e∈t,dot r (F (a e)) (G (b e))=0):
    ∃l:List E,l.Sublist t ∧ s.length*s.length≤cost n d*l.length ∧
       ∀e∈l,∀f∈l,dot r (F (a e)) (G (b f))=0:=by
  induction n generalizing t d F r with
  | zero =>
    have e:r=[]:=List.eq_nil_of_length_eq_zero dim
    exact ⟨t,.refl _,size,fun _ _ _ _=>by rw [e,dot]⟩
  | succ n ih=>
    let P (e:E):=∃q∈t,dot r (F (a e)) (G (b q))≠0
    by_cases few:2*count t P≤t.length
    · have h:=cntSplit t P
      refine ⟨select t (fun e=>¬P e),List.filter_sublist,?_,?_⟩
      · refine Nat.le_trans size (Nat.le_trans (Nat.mul_le_mul_left d
          (show t.length≤2*count t (fun e=>¬P e) by omega)) ?_)
        rw [←Nat.mul_assoc,Nat.mul_comm d]
        exact Nat.mul_le_mul_right _ (by rw [cost];omega)
      intro e h q p
      exact Classical.byContradiction (fun a=>(select_in h).2 ⟨q,(select_in p).1,a⟩)
    have inc:(select t P).Sublist t:=List.filter_sublist
    have h:s.length*s.length≤2*d*(select t P).length:=by
      rw [Nat.mul_comm 2 d,Nat.mul_assoc]
      exact Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_of_not_le few))
    obtain ⟨u,q,o,e,he,v⟩:=Foil.seat (z.cut inc) h np
    obtain ⟨f,_,j⟩:P e:=(select_in he).2
    obtain ⟨r',k,w,H⟩:=drop j
    have sub:=q.trans inc
    have k₀:r'.length=n:=by omega
    have kill (g:E) (m:g∈u):dot r (F (a e)) (G (b g))=0:=by
      obtain ⟨y,yh,ya,yb⟩:=v g m
      rw [←ya,←yb]
      exact onRow _ (inc.subset yh)
    obtain ⟨l,h₁,h₂,h₃⟩:=ih (F:=fun x=>w (F x)) (z.cut sub) o k₀
      (fun g m=>by rw [←H _ _ (kill _ m)]; exact onRow _ (sub.subset m))
    refine ⟨l,h₁.trans sub,Nat.le_trans h₂ (Nat.mul_le_mul_right _ (by rw [cost];omega)),?_⟩
    intro i p g h
    rw [H _ _ (kill _ (h₁.subset h))]
    exact h₃ i p g h

def Rectangle (t:List E) (a b:E→V) (R:V→V→Prop) := ∀e∈t,∀f∈t,R (a e) (b f)

theorem Rectangle.cut {R:V→V→Prop} (u:Rectangle t a b R) (h:l.Sublist t):Rectangle l a b R:=
  fun _ m _ n=>u _ (h.subset m) _ (h.subset n)

theorem panel (z:Sail.Ready s t a b c) (size:s.length^2≤d*t.length)
    (np:0<s.length) (r:List I) (F G:V→I→K)
    {R:V→V→Prop} (code:∀p q,R p q ↔ dot r (F p) (G q)=0)
    (onRow:∀e∈t,R (a e) (b e)):
    ∃l:List E,l.Sublist t ∧ s.length^2≤cost r.length d*l.length ∧ Rectangle l a b R:=by
  rw [Nat.pow_two] at size ⊢
  obtain ⟨l,h,q,v⟩:=slice (F:=F) (G:=G) z size np (r:=r) rfl
    (fun e h=>(code ..).mp (onRow e h))
  exact ⟨l,h,q,fun e z f u=>(code ..).mpr (v e z f u)⟩

end
end Array101.Spur
#print axioms Array101.Spur.panel
