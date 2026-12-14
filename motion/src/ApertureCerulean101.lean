import ApertureShingle101
/- Finite lists with independent algebraic closures admit arbitrary ordinary derivation relay; small lists inherit it. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

def Whistle (S:K→Prop) (l r:List K):Prop:=
  ∀P:Pen K,P.quiet S→∃Q:Pen K,Q.quiet S ∧ (∀z∈l,Q z=P z) ∧ (∀z∈r,Q z=0)

theorem relay_of_free (ch:Unramified K) (b:Base S) {l₀ r₀:List K}
    (z:Free S (r₀++l₀)) (u:∀i∈l,Dep (Gen S l₀) i) (v:∀i∈r,Dep (Gen S r₀) i):
    Whistle S l r:=by
  intro P p
  obtain ⟨Q,m,n⟩:=Pen.supply ch (Gen.base S r₀) (split_rank b z).2 P.fn
  have a:=m.nest (Gen.sub S r₀)
  exact ⟨Q,a,fun i h=>((a.eq p).gen n).dep ch (Gen.base _ _) (u i h),
    fun i h=>m.dep ch (Gen.base _ _) (v i h)⟩

theorem choose (s:Base S) (l:List K):
    ∃u:List K,u⊆l ∧ Free S u ∧ ∀x∈l,Dep (Gen S u) x:=by
  induction l generalizing S with
  | nil=>exact ⟨[],List.Subset.refl _,.nil,by simp⟩
  | cons x l ih=>
    by_cases h:Dep S x
    · obtain ⟨u,p,q,r⟩:=ih s
      refine ⟨u,List.subset_cons_of_subset x p,q,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact h.lift (Gen.sub _ _)
      exact r _ m
    obtain ⟨u,p,q,r⟩:=ih (Gen.base S [x])
    refine ⟨x::u,List.cons_subset_cons x p,.cons h q,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact Census.native (Gen.base _ _) (Gen.has _ (by simp))
    have c:=r _ m
    rw [Census.double,List.singleton_append] at c
    exact c

theorem joint (s:Base S) (u:Free S l) (v:Free (Gen S l) r):Free S (l++r):=by
  induction u with
  | nil=>
    rename_i F
    have e:Gen F []=F:=by
      funext a;exact propext ⟨fun p=>Gen.into s (.self F) (by simp) p,fun p=>Gen.sub _ _ p⟩
    rw [e] at v;exact v
  | cons a _ ih=>
    rw [List.cons_append]
    exact .cons a (ih (Gen.base _ _) (by rw [adjoin];exact v))

theorem separate (ch:Unramified K) (s:Base S) {p q:Mark K}
    (h:Whistle S (data q) (data p)):Separate S p q:=by
  obtain ⟨l,a,b,c⟩:=choose s (data p)
  obtain ⟨r,d,e,f⟩:=choose (Gen.base S l) (data q)
  refine ⟨l,r,a,d,joint s b e,c,?_⟩
  intro i v
  apply Know.dep ch (Gen.base _ _)
  intro P u
  obtain ⟨Q,j,t,w⟩:=h P (u.nest (Gen.sub _ _))
  rw [← t _ v]
  have o:Q.quiet (Gen S l):=j.gen (fun _ z=>w _ (a z))
  have y:Q.quiet (Gen (Gen S l) r):=o.gen (fun _ z=>(t _ (d z)).trans (u (Gen.has _ z)))
  exact y.dep ch (Gen.base _ _) (f i v)

open Census
theorem signals {V:Type} (ch:Unramified K) (J:Deck V) {X:Table K} (w:readable J X):
    ∃A:Ultra,J.Thick A ∧ ∀i j:Role,i≠j→
      Whistle (fiber A J.board) ((X i).map (mk A)) ((X j).map (mk A)):=by
  obtain ⟨A,Y,h⟩:=attain J X
  refine ⟨A,h.ok,?_⟩
  intro i j d
  apply relay_of_free (ch.cloud A) (ground _ _) (h.both_free w (Ne.symm d))
  · intro x u
    obtain ⟨g,m,rfl⟩:=List.mem_map.mp u
    exact h.pays i g m
  intro x u
  obtain ⟨g,m,rfl⟩:=List.mem_map.mp u
  exact h.pays j g m
end Pendulum

end
end Aperture101.Motion
