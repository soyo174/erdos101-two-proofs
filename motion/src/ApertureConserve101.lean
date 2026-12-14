import ApertureResidue101
/- A bound for each finite list, with different pin fields, gives one
   bound on the transcendence of the entire standard family. -/
namespace Aperture101.Drift
open Lean.Grind Classical Trace
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E : Type} [Field K] [Field E] {x y z u v : K} {a b c : E}
  {S U : K→Prop} {T V : E→Prop} {d k m n : Nat}


variable {R : Residue K E} {b' : List K} {l : List E}

inductive Free : (E→Prop)→List E→Prop
| nil {T : E→Prop} : Free T []
| cons {T : E→Prop} {a:E} {l:List E} : (¬Dep T a) → Free (Gen T [a]) l → Free T (a::l)

def Lifted (R : Residue K E) (U : K→Prop) (l : List E) :=
  ∀ y∈l,∃x,U x ∧ R.good x y

theorem Free.bound (h : Free T l) (s : Base S) (t : Base T) (clean : R.Clean S T)
    (u : Base U) (lifts : Lifted R U l) (d : FiniteOver (Gen S b') U) :
    l.length≤b'.length := by
  induction h generalizing S b' with
  | nil => simp
  | @cons T a l ind next ih =>
    obtain ⟨x,hx,v⟩ := lifts a (by simp)
    have k := clean.reflect s t v ind
    obtain ⟨r,e,cut⟩ := replace s u (Gen.sub S [x]) d (Gen.has S (by simp : x∈[x])) hx k
    have enough := ih (Gen.base _ _) (Gen.base _ _) (clean.step s t v ind)
      (fun _ i=>lifts _ (List.mem_cons_of_mem _ i)) cut
    rw [List.length_cons];omega

def Uniform (R : Residue K E) (S : K→Prop) (V : E→Prop) (k : Nat) :=
  ∀l:List E,(∀x∈l,V x) →
    ∃U:K→Prop,Base U ∧ Lifted R U l ∧
      ∃b:List K,b.length≤k ∧ FiniteOver (Gen S b) U

def Controls (T V : E→Prop) (k : Nat) :=
  ∃b:List E,b.length≤k ∧ (∀x∈b,V x) ∧ ∀x,V x→ Dep (Gen T b) x

theorem long_list (n : Nat) (no : ¬Controls T V n) :
    ∃l:List E,l.length=n+1 ∧ (∀x∈l,V x) ∧ Free T l := by
  induction n generalizing T with
  | zero =>
    have ex : ∃x,V x ∧ ¬Dep T x := by
      apply Classical.byContradiction
      intro miss
      exact no ⟨[],by simp,by simp,fun x h=>(show Dep T x from Classical.byContradiction
        fun b=>miss ⟨x,h,b⟩).lift (Gen.sub _ _)⟩
    obtain ⟨x,h,k⟩ := ex
    exact ⟨[x],rfl,by simpa using h, .cons k .nil⟩
  | succ n ih =>
    have ex : ∃x,V x ∧ ¬Dep T x := by
      apply Classical.byContradiction
      intro miss
      exact no ⟨[],by simp,by simp,fun x h=>(show Dep T x from Classical.byContradiction
        fun b=>miss ⟨x,h,b⟩).lift (Gen.sub _ _)⟩
    obtain ⟨x,h,k⟩ := ex
    have bad : ¬Controls (Gen T [x]) V n := by
      rintro ⟨b,l,c,m⟩
      refine no ⟨x::b,by rw [List.length_cons];omega,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|w
        · exact h
        · exact c _ w
      intro y hy
      refine (m _ hy).lift (Gen.into (Gen.base _ _) ?_ (fun _ j=>Gen.has _
        (List.mem_cons_of_mem _ j)))
      exact Gen.down (Below.self _) (by simp)
    obtain ⟨l,g,v,w⟩ := ih bad
    refine ⟨x::l,by rw [List.length_cons];omega,?_,.cons k w⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|i
    · exact h
    · exact v _ i

theorem Uniform.controls (p : Uniform R S V k) (s : Base S) (t : Base T)
    (clean : R.Clean S T) : Controls T V k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨l,e,n,f⟩ := long_list k no
  obtain ⟨U,u,lr,b,m,w⟩ := p l n
  have := f.bound s t clean u lr w
  omega

end
end Aperture101.Drift
