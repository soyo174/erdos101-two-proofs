import ApertureNumbers101
/- Field of observed coordinates in arbitrary varying finite alphabets. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : Nat→V→K} {Z : Nat→Quad V→K×K}


variable {S T : K→Prop} {q : Nat→K} {R R' : Nat→List K} {N m : Nat}
    {u : Nat→List V} {t' : Nat→List (Quad V)}

def Item (A : Ultra) (R : Nat→List K) (z : Cloud A K) :=
  ∃q:Nat→K,mk A q=z ∧ A.p (fun n=>q n∈R n)

def Scope (A : Ultra) (S : K→Prop) (R : Nat→List K) :=
  Gen (fun z=>Ground A S z ∨ Item A R z) []

theorem Scope.used (S : K→Prop) (h : A.p (fun n=>q n∈R n)) :
    Scope A S R (mk A q) := Gen.sub _ _ (.inr ⟨q,rfl,h⟩)

theorem Scope.base (A : Ultra) (S : K→Prop) (R : Nat→List K) :
    Base (Scope A S R) := Gen.base _ _

theorem Scope.increase (S : K→Prop) (h : A.p (fun n=>R n⊆R' n)) :
    Below (Scope A S R) (Scope A S R') := by
  apply Gen.into (Scope.base A S R') _ (by simp)
  rintro _ (a|⟨f,rfl,k⟩)
  · exact Gen.sub _ _ (.inl a)
  exact Scope.used S (A.more (A.both h k) (fun _ z=>z.1 z.2))

theorem Ultra.either (h : A.p (fun n=>P n ∨ Q n)) : A.p P ∨ A.p Q := by
  rcases A.side P with a|a
  · exact .inl a
  exact .inr (A.more (A.both h a) (fun _ z=>z.1.resolve_left z.2))

omit [Field K] in
theorem pieces (h : A.p (fun n=>q n∈(s.map (x n)))) :
    mk A q∈s.map (lift A x) := by
  obtain ⟨i,hi,k⟩ := A.some s (fun n i=>x n i=q n)
    (A.more h (fun _ z=>List.mem_map.mp z))
  exact List.mem_map.mpr ⟨i,hi,(agree_iff A _ _).mpr k⟩

omit [Field K] in
theorem collect (h : A.p (fun n=>q n∈Horizon.book s t (x n) (y n) (Z n))) :
    mk A q∈Horizon.book s t (lift A x) (lift A y) (lift₂ A Z) := by
  let xs := fun n=>Trace.controls s (x n) (y n)
  let ys := fun n=>Trace.controls t (fun e=>(Z n e).1) (fun e=>(Z n e).2)
  have split : A.p (fun n=>q n∈xs n ∨ q n∈ys n) :=
    A.more h (fun _ z=>List.mem_append.mp z)
  apply List.mem_append.mpr
  rcases Ultra.either split with z|z
  · left
    have a : A.p (fun n=>q n∈s.map (x n) ∨ q n∈s.map (y n)) :=
      A.more z (fun _ d=>List.mem_append.mp d)
    rcases Ultra.either a with b|b
    · exact List.mem_append.mpr (.inl (pieces b))
    exact List.mem_append.mpr (.inr (pieces b))
  right
  have a : A.p (fun n=>q n∈t.map (fun e=>(Z n e).1) ∨ q n∈t.map (fun e=>(Z n e).2)) :=
    A.more z (fun _ d=>List.mem_append.mp d)
  rcases Ultra.either a with b|b
  · exact List.mem_append.mpr (.inl (pieces (x:=fun n e=>(Z n e).1) b))
  exact List.mem_append.mpr (.inr (pieces (x:=fun n e=>(Z n e).2) b))

theorem fixed_scope (A : Ultra) (S : K→Prop) (s : List V) (t : List (Quad V))
    (x y : Nat→V→K) (Z : Nat→Quad V→K×K) :
    Below (Scope A S (fun n=>Horizon.book s t (x n) (y n) (Z n)))
      (Gen (Ground A S) (Horizon.book s t (lift A x) (lift A y) (lift₂ A Z))) := by
  apply Gen.into (Gen.base _ _) _ (by simp)
  rintro _ (a|⟨f,rfl,k⟩)
  · exact Gen.sub _ _ a
  exact Gen.has _ (collect k)


end
end Aperture101.Germ
