import AperturePrism101
/- Attach and clear a trailing transcendental variable in a polynomial test. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}
open Glint
variable {f g:ChartCoef K} {u₀ v₀:Nat→K} {p q:ExpKey}

theorem i_bump (a:p∈ilist n m) (b:n≤k):p∈ilist k m:=by
  induction m generalizing p with
  | zero=>exact a
  | succ m ih=>
    obtain ⟨i,h,q,o,rfl⟩:=in_ilist.mp a
    exact i_cons (Nat.lt_of_lt_of_le h b) (ih o)

theorem i_end (a:p∈ilist n m) (b:k<n):p++[k]∈ilist n (m+1):=by
  induction m generalizing p with
  | zero=>rw [List.mem_singleton.mp a];exact i_cons b (by simp [ilist])
  | succ m ih=>
    obtain ⟨i,h,q,o,rfl⟩:=in_ilist.mp a
    exact i_cons h (ih o)

theorem i_last (u:p∈ilist n (m+1)):
    ∃l∈ilist n m,∃j<n,p=l++[j]:=by
  induction m generalizing p with
  | zero=>
    obtain ⟨i,h,q,o,rfl⟩:=in_ilist.mp u
    rw [List.mem_singleton.mp o]
    exact ⟨[],by simp [ilist],i,h,rfl⟩
  | succ m ih=>
    obtain ⟨i,h,q,o,rfl⟩:=in_ilist.mp u
    obtain ⟨p,a,b,v,rfl⟩:=ih o
    exact ⟨i::p,i_cons h a,b,v,rfl⟩

theorem script_pad (h:n≤k) (u:∀i∈ilist n l.length,g i=f i)
    (z:∀i,i∉ilist n l.length→g i=0) :
    script k g l=script n f l:=by
  induction l generalizing f g with
  | nil=>exact u _ (by simp [ilist])
  | cons a l ih=>
    rw [script,script]
    apply stripe_pad h
    · intro i p
      apply ih
      · exact fun j b=>u _ (i_cons p b)
      intro j v
      apply z
      intro m
      obtain ⟨_,_,_,q,e⟩:=in_ilist.mp m
      exact v (by rwa [(List.cons.inj e).2])
    intro i p _
    apply script_zero
    intro j _
    apply z
    intro v
    obtain ⟨_,o,_,_,e⟩:=in_ilist.mp v
    rw [(List.cons.inj e).1] at p
    omega

theorem last_axis (n:Nat) (f:ChartCoef K) (x:K) (l:List K):
    script n f (l++[x])=script n (fun i=>stripe n (fun j=>f (i++[j])) x) l:=by
  induction l generalizing f with
  | nil=>rfl
  | cons a l ih=>simp only [List.cons_append,script,ih]

theorem coefficients (b:Base S) (h:Span S (powers x n) y):
    ∃u:Nat→K,(∀i<n,S (u i)) ∧ stripe n u x=y:=by
  induction n generalizing y with
  | zero=>exact ⟨fun _=>0,fun _ v=>by omega,(span_empty h).symm⟩
  | succ n ih=>
    obtain ⟨c,v,z,p,rfl⟩:=const_term b h
    obtain ⟨u,h,e⟩:=ih p
    let q:Nat→K:=fun i=>match i with
     | 0=>c
     | j+1=>u j
    refine ⟨q,?_,?_⟩
    · intro i t
      cases i with
      | zero=>exact v
      | succ j=>exact h j (by omega)
    change c+stripe n u x*x=_
    rw [e];grind

theorem prepared (b:Base S) (w:∀i∈ilist n m,Gen S [x] (f i)):
    ∃k≥n,∃u:K,u≠0 ∧ ∃F:ExpKey→Nat→K,(∀i,∀j<k,S (F i j)) ∧
      (∀i∈ilist n m,stripe k (F i) x=u*f i) ∧
      (∀i,i∉ilist n m→stripe k (F i) x=0):=by
  let r:=(ilist n m).map f
  have h:∀z∈r,Gen S [x] z:=by
    intro z e
    obtain ⟨i,h,rfl⟩:=List.mem_map.mp e
    exact w _ h
  obtain ⟨d,hd⟩:=denom b h
  obtain ⟨u,p,_,m'⟩:=Tin.common hd
  let k:=r.length*d+1+n
  have sub:crate (r.length*d) [x]⊆powers x k:=by
    intro z hz
    obtain ⟨j,jd,t,ht,rfl⟩:=crate_at.mp hz
    rw [show t=1 by simpa [crate] using ht,Semiring.mul_one]
    exact powers_in.mpr ⟨j,by unfold k;omega,rfl⟩
  have t(i:ExpKey):∃g:Nat→K,(∀j<k,S (g j)) ∧ stripe k g x=
      if i∈ilist n m then u*f i else 0:=by
    split
    · next h=>exact coefficients b ((m' _ (List.mem_map_of_mem h)).extend sub)
    exact coefficients b .zero
  obtain ⟨F,R⟩:=axiomOfChoice t
  exact ⟨k,by unfold k;omega,u,p,F,fun i=>(R i).1,fun i h=>by rw [(R i).2,if_pos h],
      fun i h=>by rw [(R i).2,if_neg h]⟩

def Untied (S:K→Prop) (l:List K):=
  ∀n:Nat,∀f:ChartCoef K,(∀i∈ilist n l.length,S (f i))→script n f l=0→
    ∀i∈ilist n l.length,f i=0

theorem Untied.lower (b:Base S) (u:Untied S (l++[x])):
    Untied (Gen S [x]) l:=by
  intro n f h v i e
  obtain ⟨k,o,c,q,F,H,j,r⟩:=prepared b h
  let g:ChartCoef K:=fun i=>F i.dropLast (i.getLast?.getD 0)
  have a (p:ExpKey) (k:Nat) : g (p++[k])=F p k:=by simp [g]
  have z:script k g (l++[x])=0:=by
    rw [last_axis]
    simp only [a]
    rw [script_pad (f:=fun i=>c*f i) o j r,script_scale,v,Semiring.mul_zero]
  have s₀:∀p∈ilist k (l++[x]).length,S (g p):=by
    intro p m
    rw [List.length_append,List.length_singleton] at m
    obtain ⟨l,h,i,v,rfl⟩:=i_last m
    rw [a];exact H _ _ v
  have p:∀m<k,F i m=0:=by
    intro m v
    rw [←a]
    apply u k g s₀ z
    rw [List.length_append,List.length_singleton]
    exact i_end (i_bump e o) v
  have t:=(stripe_zero p x)
  rw [j i e] at t
  grind

theorem Untied.tail (b:Base S) (u:Untied S (x::l)) : Untied S l:=by
  intro n f h v i e
  by_cases hn:0<n
  · let g:ChartCoef K:=fun i=>if i.head?=some 0 then f i.tail else 0
    have a (j:Nat) (i:ExpKey) : g (j::i)=if j=0 then f i else 0:=by simp [g]
    have z:script n g (x::l)=0:=by
      rw [script]
      apply stripe_zero
      intro j _
      by_cases p:j=0
      · simp only [a,p,if_true,v]
      apply script_zero
      intro _ _
      simp only [a,if_neg p]
    have s₀:∀p∈ilist n (x::l).length,S (g p):=by
      intro p m
      obtain ⟨j,w,l',m',rfl⟩:=in_ilist.mp m
      rw [a];split
      · exact h _ m'
      exact b.zero
    have q:=u n g s₀ z _ (i_cons hn e)
    simpa [a] using q
  cases l with
  | nil=>rw [List.mem_singleton.mp e];exact v
  | cons t r=>
    obtain ⟨j,h,_⟩:=in_ilist.mp e
    omega

theorem Untied.last (b:Base S) (u:Untied S (l++[x])):¬Dep S x:=by
  have p:Untied S [x]:=by
    induction l with
    | nil=>exact u
    | cons a t ih=>exact ih (u.tail b)
  rintro ⟨n,h⟩
  obtain ⟨c,k,y⟩:=coefficients b h
  let d:=fun i:Nat=>if i=n then (1:K) else 0
  let e:=fun i:Nat=>if i<n then c i else 0
  let f:ChartCoef K:=fun j=>d (j.head?.getD 0)-e (j.head?.getD 0)
  have e₀:stripe (n+1) e x=x^n:=by
    rw [stripe_pad (u₀:=c) (Nat.le_succ n) (fun _ h=>if_pos h)
      (fun _ p _=>if_neg (by omega)),y]
  have z:script (n+1) f [x]=0:=by
    change stripe (n+1) (fun i=>d i-e i) x=0
    rw [stripe_diff,e₀,stripe_single (Nat.lt_succ_self n) 1 x]
    grind
  have t:∀i∈ilist (n+1) [x].length,S (f i):=by
    intro i m
    apply b.sub
    · unfold d;split;exact b.one;exact b.zero
    unfold e;split
    · next h=>exact k _ h
    exact b.zero
  have j:=p _ _ t z [n] (i_cons (Nat.lt_succ_self n) (by simp [ilist]))
  simp [f,d,e] at j
  <;> grind

theorem Untied.free (b:Base S) (u:Untied S l.reverse):Free S l:=by
  induction l generalizing S with
  | nil=>exact .nil
  | cons x t ih=>
    rw [List.reverse_cons] at u
    exact .cons (u.last b) (ih (Gen.base _ _) (u.lower b))

end
end Aperture101.Motion
