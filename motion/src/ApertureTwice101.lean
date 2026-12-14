import ApertureJets101
/- Lift the true jets, then descend finite differentiated equations. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint Array101.OrderCut
open CapVal101 CapViewAD101

def foldJet (A:Ultra) (P:Nat→Jet K) : Jet (Cloud A K) :=
  ⟨mk A (fun n=>(P n).dx),mk A (fun n=>(P n).dy),
    mk A (fun n=>(P n).ax),mk A (fun n=>(P n).ay)⟩

def unfoldJet (A:Ultra) (P:Jet (Cloud A K)) (n:Nat) : Jet K :=
  ⟨rep A P.dx n,rep A P.dy n,rep A P.ax n,rep A P.ay n⟩

omit [Field K] in
theorem fold_unfold (A:Ultra) (P:Jet (Cloud A K)) :
    foldJet A (unfoldJet A P)=P := by
  simp only [foldJet,unfoldJet,rep_eq]

theorem foot_iff {s m a c x:Nat→K} {P:Nat→Jet K} :
    Foot (mk A s) (mk A m) (mk A a) (mk A c) (mk A x) (foldJet A P) ↔
      A.p (fun n=>Foot (s n) (m n) (a n) (c n) (x n) (P n)):=by
  let h:=fun n=>(P n).dx
  let u:=fun n=>(P n).dy
  let b:=fun n=>(P n).ay
  let r:=fun n=>s n*h n+m n*(x n-c n)
  let t:=fun n=>s n*(P n).ax+2*m n*h n+a n*(x n-c n)
  change (mk A h≠mk A (fun _=>0) ∧ mk A u=mk A r ∧ mk A b=mk A t) ↔ _
  rw [diff_iff,agree_iff,agree_iff]
  exact ⟨fun j=>A.both j.1 (A.both j.2.1 j.2.2),
    fun j=>⟨A.more j (fun _ h=>h.1),A.more j (fun _ h=>h.2.1),A.more j (fun _ h=>h.2.2)⟩⟩

theorem descend (p:Movable k t (lift A X) (lift₂ A Z)) :
    A.p (fun n=>Movable k t (X n) (Z n)) := by
  obtain ⟨J,p⟩:=p
  let F:=fun n i=>unfoldJet A (J i) n
  suffices g:A.p (fun n=>∀e∈t,Flex k e (X n) (Z n e).1 (F n)) from
    A.more g (fun n h=>⟨F n,h⟩)
  apply A.every t (fun n e=>Flex k e (X n) (Z n e).1 (F n))
  intro e he
  obtain ⟨m,a,s⟩:=p e he
  let H:=fun (n:Nat) (i:Role)=>Foot (Z n e).1 (rep A m n) (rep A a n) (X n (pick k .D e))
    (X n (pick k i e)) (F n (pick k i e))
  have u:A.p (fun n=>∀i∈[Role.A,.B,.C],H n i):=by
    apply A.every _ H
    intro i hi
    apply (foot_iff (P:=unfoldJet A (J (pick k i e)))).mp
    rw [fold_unfold,rep_eq,rep_eq]
    exact s i (by intro h;subst i;simp at hi)
  refine A.more u ?_
  intro n n₀
  exact ⟨rep A m n,rep A a n,fun i e=>n₀ _ (by cases i <;> simp_all)⟩

def OnRoll (k:Nat) (t:List (Quad V)) (X Y:V→K) (Z:Quad V→K×K) :=
  ∀e∈t,∀i,Y (pick k i e)=(Z e).1*X (pick k i e)+(Z e).2

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem from_roll (c:Unramified K) (cp:Supremum K)
    {L:Nat→List (K×K)}
    (h:A.p (fun n=>OnRoll k t (X n) (Y n) (Z n) ∧ (L n).length≤m ∧
       ∀e∈t,sky (X n) (Y n) (pick k .D e)∈L n ∧ Array101.Rill.spare k (X n) (coffer cp n (L n)) e)):
    A.p (fun n=>Movable k t (X n) (Z n)) := by
  apply descend
  apply launch (h:=lift A Y) (c.cloud A) (records_base A cp L)
  · intro e he i
    exact (agree_iff A (fun n=>Y n (pick k i e))
      (fun n=>(Z n e).1*X n (pick k i e)+(Z n e).2)).mpr (A.more h (fun n hn=>hn.1 _ he i))
  · intro e he
    exact records_hold cp (m:=m) (a:=fun n=>X n (pick k .D e)) (b:=fun n=>Y n (pick k .D e))
      (A.more h (fun n hn=>⟨(hn.2.2 _ he).1,hn.2.1⟩))
  intro e he i hi
  apply no_equation
  refine A.more h ?_
  intro n hn
  have v:=(hn.2.2 e he).2
  cases i
  · exact v.1
  · exact v.2.1
  · exact v.2.2
  contradiction

end
end Aperture101.Motion
