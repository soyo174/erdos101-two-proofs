import ApertureConserve101
/- A free choice of germ on Nat, by the same elementary tower lemma
   used in the secant-ring construction. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


def Tail (P : Nat→Prop) := ∃N:Nat,∀n,N≤n→P n

structure Wide where
  p : (Nat→Prop)→Prop
  tails : ∀ ⦃P⦄, Tail P → p P
  no : ¬ p (fun _=>False)
  both : ∀ ⦃P Q⦄, p P → p Q → p (fun n=>P n ∧ Q n)
  more : ∀ ⦃P Q⦄, p P → (∀n,P n→Q n) → p Q

structure Ultra extends Wide where
  side : ∀P:Nat→Prop,p P ∨ p (fun n=>¬P n)

namespace Wide

def Le (a b : Wide) := ∀P,a.p P→b.p P

theorem refl (a : Wide) : Le a a := fun _ x=>x

theorem trans {a b c : Wide} (h : Le a b) (g : Le b c) : Le a c := fun P w=>g P (h P w)

theorem anti {a b : Wide} (h : Le a b) (g : Le b a) : a=b := by
  cases a;cases b;congr
  exact funext fun P=>propext ⟨h P,g P⟩

def initial : Wide where
  p := Tail
  tails := fun _ h=>h
  no := fun ⟨i,w⟩=>w i (Nat.le_refl _)
  both := by
    rintro P Q ⟨n,w⟩ ⟨m,g⟩
    exact ⟨n+m,fun i e=>⟨w _ (by omega),g _ (by omega)⟩⟩
  more := by
    rintro P Q ⟨n,w⟩ m
    exact ⟨n,fun i h=>m i (w i h)⟩

def join (C : Wide→Prop) (h : Chain Le C) : Wide where
  p := fun P=>Tail P ∨ ∃a,C a∧a.p P
  tails := fun _ a=>.inl a
  no := by
    rintro (q|⟨a,_,q⟩)
    · exact initial.no q
    · exact a.no q
  both := by
    rintro P Q (p|⟨a,ac,p⟩) (q|⟨b,bc,q⟩)
    · exact .inl (initial.both p q)
    · exact .inr ⟨b,bc,b.both (b.tails p) q⟩
    · exact .inr ⟨a,ac,a.both p (a.tails q)⟩
    rcases h a ac b bc with l|r
    · exact .inr ⟨b,bc,b.both (l P p) q⟩
    · exact .inr ⟨a,ac,a.both p (r Q q)⟩
  more := by
    rintro P Q (p|⟨a,ac,p⟩) g
    · exact .inl (initial.more p g)
    · exact .inr ⟨a,ac,a.more p g⟩

def up (C : Wide→Prop) := if h : Chain Le C then join C h else initial

theorem ub (C : Wide→Prop) (h : Chain Le C) (a : Wide) (e : C a) : Le a (up C) := by
  rw [up,dif_pos h]
  exact fun _ u=>.inr ⟨a,e,u⟩

theorem lb (C : Wide→Prop) (h : Chain Le C) (a : Wide)
    (e : ∀b,C b→Le b a) : Le (up C) a := by
  rw [up,dif_pos h]
  rintro P (p|⟨b,c,p⟩)
  · exact a.tails p
  · exact e b c _ p

def thicken (a : Wide) (P : Nat→Prop) (h : ¬a.p (fun n=>¬P n)) : Wide where
  p := fun Q=>a.p (fun n=>P n→Q n)
  tails := fun _ t=>a.more (a.tails t) (fun _ v _=>v)
  no := h
  both := fun _ _ p q=>a.more (a.both p q) (fun _ v g=>⟨v.1 g,v.2 g⟩)
  more := fun _ _ p g=>a.more p (fun n v w=>g n (v w))

def lacks (a : Wide) (P : Nat→Prop) := ¬a.p P ∧ ¬a.p (fun n=>¬P n)

def step (a : Wide) :=
  if h : ∃P,lacks a P then thicken a (choose h) (choose_spec h).2 else a

theorem inc (a : Wide) : Le a (step a) := by
  unfold step
  split
  · exact fun _ p=>a.more p (fun _ u _=>u)
  · exact refl a

theorem exists_ultra : Nonempty Ultra := by
  obtain ⟨a,eq⟩ := Trace.fixed Le refl @trans @anti up step ub lb inc
  refine ⟨a,?_⟩
  intro P
  apply Classical.byContradiction
  intro no
  have l : ∃Q,lacks a Q := ⟨P,fun t=>no (.inl t),fun t=>no (.inr t)⟩
  have t : (step a).p (choose l) := by
    rw [step,dif_pos l]
    exact a.tails ⟨0,fun _ _ e=>e⟩
  rw [eq] at t
  exact (choose_spec l).1 t

end Wide

def free : Ultra := Classical.choice Wide.exists_ultra

namespace Ultra
variable {A : Ultra}

theorem exists_at (a : A.p P) : ∃n,P n :=
  Classical.byContradiction fun no=>A.no (A.more a (fun n h=>no ⟨n,h⟩))

theorem all (A : Ultra) (a : ∀n,P n) : A.p P := A.tails ⟨0,fun n _=>a n⟩

theorem every (A : Ultra) (l : List I) (f : Nat→I→Prop)
    (h : ∀i∈l,A.p (fun n=>f n i)) : A.p (fun n=>∀i∈l,f n i) := by
  induction l with
  | nil => exact A.all (by simp)
  | cons i l ih =>
    have a := h i (by simp)
    have b := ih (fun j m=>h j (List.mem_cons_of_mem _ m))
    apply A.more (A.both a b)
    intro n q j m
    rcases List.mem_cons.mp m with rfl|e
    · exact q.1
    · exact q.2 _ e

end Ultra

end
end Aperture101.Germ
