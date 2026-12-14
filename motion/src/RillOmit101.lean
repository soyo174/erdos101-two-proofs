import RillPages101
namespace Array101.Rill
open Array101.Sail
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}

def few (t:List (Quad V)) (x:V→K) (i o:Role) (Q:Nat) :=
  ∀M:V→List K,(∀v,(M v).length≤Q) →
    6*count t (fun e=>x (name o e)∈M (name i e))≤t.length

theorem rare_read (law:Abel.NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (ne:i≠o) (R:K) (d Q:Nat) :
    ∃n:Nat,∀{t:List (Quad V)} {x:V→K} {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K},
      n≤t.length → Tide A R d t x X Y W →
      (∀e∈t,∀f∈t,x (name i e)=x (name i f)) → A.p (fun r=>few t (X r) i o Q):=by
  let D:=d*(6*Q)
  obtain ⟨m,ε,ep,y⟩:=Band.separated law bar cp ne R (2*D*(2*D))
  refine ⟨m^2+1,?_⟩
  intro t x A X Y W j g fix
  have p : A.p (fun r=>∀e∈t,∀f∈t,Box ε (X r (name i e)-X r (name i f))):=by
    refine every t (fun r e=>∀f∈t,Box ε (X r (name i e)-X r (name i f))) ?_
    intro e h
    refine every t (fun r f=>Box ε (X r (name i e)-X r (name i f))) ?_
    intro f u
    have z:=(g.axis _ h i).sub (g.axis _ u i)
    rw [fix _ h _ u] at z
    refine A.more (z _ ep) ?_
    intro n h
    unfold Box at *
    grind
  refine A.more (A.both p g.real) ?_
  rintro n ⟨close,s,r,den⟩ M size
  have f:=(sides r.gr).2.2
  have m':m<s.length:=by
    apply Nat.lt_of_not_ge
    intro v
    have:=Nat.pow_le_pow_left v 2
    omega
  obtain ⟨l,h,k⟩:∃l:Role,l≠i ∧ l≠o:=by
    cases i <;> cases o <;> solve | (refine ⟨.A,?_,?_⟩ <;> simp) | (refine ⟨.B,?_,?_⟩ <;> simp) | (refine ⟨.C,?_,?_⟩ <;> simp)
  have G:Ready s t (name i) (name o) (name l):=
    ⟨r.gr.nd,designate r.gr _,designate r.gr _,designate r.gr _,
      fun _ he _ hf=>role_unique r.gr ne he hf,fun _ he _ hf=>role_unique r.gr h.symm he hf,
      fun _ he _ hf=>role_unique r.gr k.symm he hf⟩
  apply Nat.le_of_not_lt
  intro q
  let P:=fun e=>X n (name o e)∈M (name i e)
  have z:t.length≤6*(select t P).length:=Nat.le_of_lt q
  have u:(select t P).Sublist t:=List.filter_sublist
  obtain ⟨U,v,a,F,fx⟩:=Sail.choose_one 0 (name i) M (fun e=>X n (name o e))
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (by omega : 0<t.length) z))
    (fun _ h=>(select_in h).2) (fun _ _=>size _)
  have e:s.length*s.length≤D*U.length:=by
    unfold D
    rw [←Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans den (Nat.mul_le_mul_left _ (Nat.le_trans z (Nat.mul_le_mul_left _ a)))
  obtain ⟨L,p,q,c,_,cover⟩:=Foil.seat (G.cut (v.trans u)) e (by omega)
  have ht:=p.trans (v.trans u)
  rw [←Nat.pow_two] at q
  apply y (Nat.le_of_lt m') q (r.restrict ht)
  intro e he f hf
  have z (e) (he:e∈L):X n (name o e)=F (name i c):=by
    obtain ⟨q,v,w,x⟩:=cover _ he
    rw [←x,fx _ v,w]
  refine ⟨close _ (ht.subset he) _ (ht.subset hf),?_⟩
  rw [z _ he,z _ hf]
  unfold Box
  grind

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cloak {o₁ o₂ o₃:Role} (a:few t x i o₁ B) (b:few t x i o₂ B)
    (c:few t x i o₃ B) (menu:V→List K) (small:∀v,(menu v).length≤B):
    ∃l:List (Quad V),l.Sublist t ∧ t.length≤2*l.length ∧ ∀e∈l,
      x (name o₁ e)∉menu (name i e) ∧ x (name o₂ e)∉menu (name i e) ∧
      x (name o₃ e)∉menu (name i e):=by
  let P:=fun r e=>x (name r e)∈menu (name i e)
  let Q:=fun e=>¬P o₁ e ∧ ¬P o₂ e ∧ ¬P o₃ e
  refine ⟨select t Q,List.filter_sublist,?_,fun _ h=>(select_in h).2⟩
  have f:t.length≤count t (P o₁)+count t (P o₂)+count t (P o₃)+count t Q:=by
    rw [count_total,count_total,count_total,count_total,←total_plus,←total_plus,←total_plus]
    refine Nat.le_trans (Nat.le_of_eq (show t.length=total t (fun _=>1) by rw [total_flat,Nat.mul_one]))
      (total_mono _ ?_)
    intro e _
    dsimp [yes,Q]
    split <;> split <;> split <;> split <;> grind
  have v₁:6*count t (P o₁)≤t.length:=a menu small
  have v₂:6*count t (P o₂)≤t.length:=b menu small
  have v₃:6*count t (P o₃)≤t.length:=c menu small
  change t.length≤2*count t Q
  omega

end
end Array101.Rill
#print axioms Array101.Rill.rare_read
#print axioms Array101.Rill.cloak
