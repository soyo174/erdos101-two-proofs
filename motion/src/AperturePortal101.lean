import ApertureRiverPair101
/- Exchange generators, then pass to the two ordinary coordinate derivations on a free pair. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian
variable {L:List K}

theorem adjoin (S:K→Prop) (x:K) (l:List K) : Gen (Gen S [x]) l=Gen S (x::l):=by
  funext a;apply propext
  constructor
  · exact fun h=>Gen.into (Gen.base S (x::l))
      (Gen.down (.self S) (by simp)) (b:=l) (fun _ e=>Gen.has S (List.mem_cons_of_mem x e)) h
  apply Gen.into (Gen.base _ _) ((Gen.sub S _).trans (Gen.sub _ _))
  intro y h
  rcases List.mem_cons.mp h with rfl|u
  · exact Gen.sub _ _ (Gen.has _ (by simp))
  exact Gen.has _ u

theorem fewer (s:Base S) (h:¬Free S l):∃r:List K,r.length<l.length ∧ FiniteOver (Gen S r) (Gen S l):=by
  induction l generalizing S with
  | nil=>exact (h .nil).elim
  | cons x l ih=>
    by_cases t:Dep S x
    · refine ⟨l,by simp,?_⟩
      rw [←gen_both]
      exact (t.lift (Gen.sub _ _)).single (Gen.base _ _)
    obtain ⟨r,a,q⟩:=ih (Gen.base _ _) (fun y=>h (.cons t y))
    rw [adjoin,adjoin] at q
    exact ⟨x::r,by simp [a],q⟩

theorem rank_transport (s:Base S) (h:Free S l) (q:r.length≤l.length)
    (support:∀a∈l,Gen S r a):Free S r:=by
  apply Classical.byContradiction;intro u
  obtain ⟨r',v,m⟩:=fewer s u
  exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le v q) (Sundial.arity h s (Gen.base _ _) m support)

theorem split_rank (s:Base S) (h:Free S (l++r)): Free S l ∧ Free (Gen S l) r:=by
  induction l generalizing S with
  | nil=>
    have e:Gen S []=S:=by
      funext a;exact propext ⟨fun p=>Gen.into s (.self S) (by simp) p,fun p=>Gen.sub _ _ p⟩
    rw [e];exact ⟨.nil,h⟩
  | cons x l ih=>
    rw [List.cons_append] at h
    cases h with
    | cons v t=>
      obtain ⟨u,w⟩:=ih (Gen.base _ _) t
      rw [adjoin] at w; exact ⟨.cons v u,w⟩

theorem pair_diff (s:Base S) (h:Free S [x,y]) (p:S u) (q:S v):
    ∃D:Diff (Gen S [x,y]),(∀i,S i→D.fn i=0) ∧ D.fn x=u ∧ D.fn y=v:=by
  cases h with
  | cons x₀ h=>
    cases h with
    | cons y₀ h=>
      obtain ⟨D,e,r⟩:=extend_one s (Gen.sub _ _ p) (independent (idle s) s x₀ _)
      obtain ⟨F,g,t⟩:=extend_one (Gen.base _ _) (Gen.sub _ _ (Gen.sub _ _ q))
        (independent D (Gen.base _ _) y₀ _)
      rw [←adjoin]
      exact ⟨F,fun i m=>(g (Gen.sub _ _ m)).trans (e m),(g (Gen.has _ (by simp))).trans r,t⟩

theorem rank_shortens (b:Base S) (h:Free S l) (e:∀x∈l,Gen S r x):l.length≤r.length:=by
  apply Sundial.arity h b (Gen.base S r) _ e
  refine ⟨[1],fun {x} g=>?_⟩
  rw [←Semiring.mul_one x]
  exact .smul g (.use (by simp))

theorem Generic.independent (p:Generic K) (i j:Role)
    (hi:i≠.D) (hj:j≠.D) (ij:i≠j):
    Free p.T [p.x i,p.y i] ∧ Free (Gen p.T [p.x i,p.y i]) [p.x j,p.y j] :=by
  obtain ⟨o,io,jo,fo⟩:=Sundial.fourth i j .D
  have covers : ∀h:Role,h≠.D→h=i ∨ h=j ∨ h=o:=by
    intro h m
    grind [cases Role]
  have known (S:K→Prop) (u:S (p.t)) (v:S p.s) (a:S (p.x i))
      (b:S (p.x j)) (c:S (p.x o)):
      ∀x∈[p.t,p.s,p.x .A,p.x .B,p.x .C],S x:=by
    have t (h)(e:h≠Role.D):S (p.x h):=by rcases covers h e with rfl|rfl|rfl <;> assumption
    simp [u,v,t .A (by intro e;cases e),t .B (by intro e;cases e),t .C (by intro e;cases e)]
  have ne:p.x i-p.x j≠0:=by
    intro m
    have eq:p.x i=p.x j:=by grind
    have h:=rank_shortens p.base p.gen (r:=[p.t,p.s,p.x j,p.x o])
      (known _ (Gen.has _ (by simp)) (Gen.has _ (by simp)) (Gen.has _ (by simp [eq]))
        (Gen.has _ (by simp)) (Gen.has _ (by simp)))
    simp at h
  let r:=[p.x i,p.y i,p.x j,p.y j,p.x o]
  have b:=Gen.base p.T r
  have x:Gen p.T r (p.x i):=Gen.has _ (by simp [r])
  have z:Gen p.T r (p.x j):=Gen.has _ (by simp [r])
  have y:Gen p.T r (p.y i):=Gen.has _ (by simp [r])
  have w:Gen p.T r (p.y j):=Gen.has _ (by simp [r])
  have f:=b.mul (b.sub y w) (b.inv (b.sub x z) ne)
  rw [show p.y i-p.y j=p.s*(p.x i-p.x j) by rw [p.pos,p.pos];grind,
    Semiring.mul_assoc,Field.mul_inv_cancel ne,Semiring.mul_one] at f
  have q:=b.sub y (b.mul f x)
  rw [show p.y i-p.s*p.x i=p.t by rw [p.pos];grind] at q
  have h:=rank_transport p.base p.gen (r:=r) (Nat.le_refl 5)
    (known _ q f x z (Gen.has _ (by simp [r])))
  have d:=split_rank (l:=[p.x i,p.y i,p.x j,p.y j]) (r:=[p.x o]) p.base h
  exact split_rank (l:=[p.x i,p.y i]) (r:=[p.x j,p.y j]) p.base d.1

end
end Aperture101.Motion
