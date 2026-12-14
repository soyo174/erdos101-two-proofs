import ApertureInkwell101
/- Countably many events of vanishing upper density in a changing finite array can be removed together. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Hol (count)
variable {A:Ultra} {t l₁:Nat→List V} {pay:Nat→Nat}
  {P G:(Nat→V)→Prop} {q j:Nat}


def Seen (A:Ultra) (t:Nat→List V) (z:Nat→V):Prop:=A.p (fun n=>z n∈t n)

def Fog (A:Ultra) (t:Nat→List V) (pay:Nat→Nat) (P:(Nat→V)→Prop):Prop:=
  ∀q:Nat,0<q→∃U:Nat→V→Prop,A.p (fun n=>q*count (t n) (U n)≤pay n) ∧
    ∀z,Seen A t z→P z→A.p (fun n=>U n (z n))

namespace Fog

theorem mono (p:Fog A t pay P) (d:∀z,Seen A t z→G z→P z):Fog A t pay G:=by
  intro q h
  obtain ⟨U,g,m⟩:=p q h
  exact ⟨U,g,fun z a r=>m z a (d z a r)⟩

theorem join (h:Fog A t pay P) (g:Fog A t pay G):Fog A t pay (fun z=>P z ∨ G z):=by
  intro q p
  obtain ⟨u,m,t₀⟩:=h (2*q) (by omega)
  obtain ⟨v,b,s⟩:=g (2*q) (by omega)
  refine ⟨fun n e=>u n e ∨ v n e,A.more (A.both m b) ?_,?_⟩
  · rintro n ⟨t₁,s₁⟩
    have d:count (t n) (fun e=>u n e ∨ v n e)≤count (t n) (u n)+count (t n) (v n):=
      Radar.count_union (t n) (fun _ _ f=>f)
    have e:=Nat.mul_le_mul_left (2*q) d
    rw [Nat.mul_add,Nat.mul_assoc] at e
    change q*count (t n) (fun e=>u n e ∨ v n e)≤pay n
    omega
  intro z a d
  rcases d with d|d
  · exact A.more (t₀ z a d) (fun _ x=>.inl x)
  exact A.more (s z a d) (fun _ x=>.inr x)

theorem vanish (l:List V) (p:V→Prop) (h:∀x,¬p x):count l p=0:=by
  have b:Net.part l p=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m;exact h x (Net.mem.mp m).2
  exact congrArg List.length b

theorem empty (A:Ultra) (t:Nat→List V) (pay:Nat→Nat):Fog A t pay (fun _=>False):=by
  intro q _
  refine ⟨fun _ _=>False,A.all ?_,fun _ _ d=>False.elim d⟩
  intro n
  rw [vanish _ _ (by simp),Nat.mul_zero];exact Nat.zero_le _

theorem finite (l:List I) {U:I→(Nat→V)→Prop} (f:∀i∈l,Fog A t pay (U i)) :
    Fog A t pay (fun z=>∃i∈l,U i z):=by
  induction l with
  | nil=>simpa using empty A t pay
  | cons i l ih=>
    apply ((f i (by simp)).join (ih (fun j h=>f j (List.mem_cons_of_mem _ h)))).mono
    rintro z _ ⟨j,m,h⟩
    rcases List.mem_cons.mp m with rfl|b
    · exact .inl h
    exact .inr ⟨_,b,h⟩

def top (P:Nat→Prop):Nat→Nat
  | 0=>0
  | n+1=>if P (n+1) then n+1 else top P n

theorem top_holds {P:Nat→Prop} (p:P 0) (n:Nat):P (top P n):=by
  induction n with
  | zero=>exact p
  | succ n ih=>rw [top];split <;>assumption

theorem top_large {P:Nat→Prop} (a:P j) (h:j≤n): j≤top P n:=by
  induction n with
  | zero=>exact h
  | succ n ih=>
    rw [top];split
    · exact h
    apply ih
    by_cases u:j=n+1
    · subst j;contradiction
    omega

def cap (U:Nat→Nat→V→Prop) (n j:Nat) (x:V):Prop:=∃i:Nat,i<j ∧ U i n x

def fits (q tCost:Nat) (l:List V) (U:Nat→Nat→V→Prop) (n j:Nat):Prop:=
  2^j*(q*count l (cap U n j))+tCost≤2^j*tCost

theorem fits_zero (q tCost:Nat) (l:List V) (U:Nat→Nat→V→Prop) (n:Nat):
    fits q tCost l U n 0:=by
  unfold fits;rw [vanish _ _ (by simp [cap])];simp

theorem fits_next {tCost:Nat} {l:List V} {U:Nat→Nat→V→Prop}
    (h:fits q tCost l U n j) (b:2^(j+1)*(q*count l (U j n))≤tCost):
    fits q tCost l U n (j+1):=by
  have c:count l (cap U n (j+1))≤count l (cap U n j)+count l (U j n):=by
    apply Radar.count_union
    rintro x _ ⟨i,d,v⟩
    by_cases p:i=j
    · subst i;exact .inr v
    exact .inl ⟨_,by omega,v⟩
  have w:=Nat.mul_le_mul_left (2^(j+1)) (Nat.mul_le_mul_left q c)
  rw [Nat.mul_add,Nat.mul_add] at w
  unfold fits at h ⊢
  rw [Nat.pow_succ,Nat.mul_comm (2^j) 2] at b w ⊢
  simp only [Nat.mul_assoc 2] at b w ⊢
  omega

theorem sequence {F:Nat→(Nat→V)→Prop} (h:∀i,Fog A t pay (F i)):
    Fog A t pay (fun z=>∃i,F i z):=by
  intro q p
  obtain ⟨U,b⟩:=Classical.axiomOfChoice (fun i=>h i (2^(i+1)*q)
    (Nat.mul_pos (Nat.pow_pos (by decide)) p))
  let L:=fun n=>fits q (pay n) (t n) U n
  have holds:∀i,A.p (fun n=>L n i):=by
    intro i
    induction i with
    | zero=>exact A.all (fun _=>fits_zero ..)
    | succ i ih=>
      apply A.more (A.both ih (b i).1)
      rintro n ⟨u,v⟩
      rw [Nat.mul_assoc] at v
      exact fits_next u v
  refine ⟨fun n=>cap U n (top (L n) n),A.all ?_,?_⟩
  · intro n
    have a:=top_holds (P:=L n) (fits_zero ..) n
    unfold L fits at a
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) a) (Nat.pow_pos (by decide))
  rintro z d ⟨i,v⟩
  have c:A.p (fun n=>i+1≤n):=A.tails ⟨i+1,fun _ u=>u⟩
  exact A.more (A.both (A.both c (holds (i+1))) ((b i).2 _ d v)) (fun _ g=>
    ⟨i,top_large g.1.2 g.1.1,g.2⟩)

theorem crop (h:Fog A t pay P) {d:Nat} (dp:0<d) (b:∀n,(l₁ n).Sublist (t n))
    (tall:A.p (fun n=>pay n≤d*(l₁ n).length)):
    ∃l₂:Nat→List V,(∀n,(l₂ n).Sublist (l₁ n)) ∧ A.p (fun n=>pay n≤(2*d)*(l₂ n).length) ∧
      ∀z,Seen A l₂ z→¬P z:=by
  obtain ⟨U,f,g⟩:=h (2*d) (by omega)
  refine ⟨fun n=>Net.part (l₁ n) (fun i=>¬U n i),fun _=>List.filter_sublist,
    A.more (A.both f tall) ?_,?_⟩
  · rintro n ⟨p,r⟩
    have e:count (l₁ n) (U n)≤count (t n) (U n):=
      ((b n).filter (fun i=>decide (U n i))).length_le
    have u:(l₁ n).length≤count (l₁ n) (U n)+count (l₁ n) (fun i=>¬U n i):=by
      have a:=Radar.count_union (p:=fun _=>True) (q:=U n) (w:=fun i=>¬U n i)
        (l₁ n) (fun i _ _=>Classical.em _)
      have v:Net.part (l₁ n) (fun _=>True)=l₁ n:=by
        exact List.filter_eq_self.mpr (fun _ _=>by simp)
      rw [v] at a
      exact a
    have hh:=Nat.mul_le_mul_left (2*d) (Nat.le_trans u (Nat.add_le_add_right e _))
    rw [Nat.mul_add,Nat.mul_assoc] at hh
    change pay n≤2*d*count (l₁ n) (fun i=>¬U n i)
    omega
  intro z a v
  have w:Seen A t z:=A.more a (fun n m=>(b n).subset (Net.mem.mp m).1)
  exact A.no (A.more (A.both a (g z w v)) (fun _ c=>(Net.mem.mp c.1).2 c.2))

end Fog
end Ridge
end
end Aperture101.Motion
