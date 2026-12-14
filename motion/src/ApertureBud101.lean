import ApertureSeed101
/- Exact converse to Untied.free in any characteristic-zero coefficient field, including genuine ultrapowers. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Glint
variable {f:ChartCoef K}

theorem Unramified.beyond (o:Unramified K) (l:List K) :
    ∃n:Nat,∀k:Nat,n≤k→(k:K)∉l:=by
  induction l with
  | nil=>exact ⟨0,by simp⟩
  | cons a l ih=>
    obtain ⟨n,h⟩:=ih
    by_cases u:∃m:Nat,(m:K)=a
    · obtain ⟨m,rfl⟩:=u
      refine ⟨n+m+1,?_⟩
      intro k p t
      rcases List.mem_cons.mp t with e|b
      · have c:=o (k-m) (by omega)
        have v:(k:K)=((k-m:Nat):K)+(m:K):=by
          rw [←Semiring.natCast_add,Nat.sub_add_cancel (by omega)]
        grind
      exact h k (by omega) b
    exact ⟨n,fun k c p=>(List.mem_cons.mp p).elim (fun w=>u ⟨k,w⟩) (h k c)⟩

theorem Unramified.stripe_only {f:Nat→K} (o:Unramified K)
    (h:∀i<k,S (f i)) (b:Base S) (w:¬Dep S x)
    (q:stripe k f x=0) : ∀i<k,f i=0:=by
  intro j t
  apply Classical.byContradiction
  intro no
  obtain ⟨l,_,d⟩:=few_roots (u₀:=f) ⟨j,t,no⟩
  obtain ⟨n,h₀⟩:=o.beyond l
  exact h₀ n .refl (d _ ((stripe_from h b).rigid b w q _))

theorem script_valid (b:Base S) (p:∀j∈ilist n l.length,S (f j))
    (a:∀x∈l,S x):S (script n f l):=by
  induction l generalizing f with
  | nil=>exact p [] (by simp [ilist])
  | cons x l ih=>
    rw [script]
    have g:Below (Gen S [x]) S:=Gen.into b (fun _ h=>h) (by simp [a x (by simp)])
    apply g
    exact (stripe_from (u₀:=fun j=>script n (fun i=>f (j::i)) l)
      (fun j m=>ih (fun i v=>p _ (i_cons m v)) (fun y e=>a y (by simp [e]))) b).value _

theorem script_untied (o:Unramified K) (b:Base S) (g:Free S l.reverse) : Untied S l:=by
  induction l with
  | nil=>
    intro n f _ h i v
    simp only [ilist,List.length_nil,List.mem_singleton] at v
    rw [v];exact h
  | cons x l ih=>
    rw [List.reverse_cons] at g
    obtain ⟨u,v⟩:=split_rank b g
    have wx:¬Dep (Gen S l.reverse) x:=by cases v with | cons q _=>exact q
    intro n f p h i w
    obtain ⟨j,e,m,r,rfl⟩:=in_ilist.mp w
    have k:=o.stripe_only (f:=fun t=>script n (fun z=>f (t::z)) l)
      (fun a m=>script_valid (Gen.base S l.reverse)
        (fun t v=>Gen.sub _ _ (p _ (i_cons m v))) (fun y c=>Gen.has _ (by simp [c])))
      (Gen.base _ _) wx h
    exact ih u n (fun z=>f (j::z)) (fun z q=>p _ (i_cons e q)) (k j e) _ r

theorem graph_dep (o:Unramified K) (b:Base S) (g:Free S [x,y])
    (p:∀i∈ilist n 3,S (f i)) (h:∃i∈ilist n 3,f i≠0) (z₀:script n f [z,x,y]=0):
    Dep (Gen S [x,y]) z:=by
  apply Classical.byContradiction
  intro v
  have g₀:Free S [x,y,z]:=by
    rw [←adjoin] at v
    cases g with
    | cons a t=>cases t with
      | cons d _=>exact .cons a (.cons d (.cons v .nil))
  have q:=rank_transport (r:=[z,x,y].reverse) b g₀ (by simp) (fun a h=>Gen.has _ (by simp at *;grind))
  obtain ⟨i,m,k⟩:=h
  exact k (script_untied o b q n f p z₀ i m)

end
end Aperture101.Motion
