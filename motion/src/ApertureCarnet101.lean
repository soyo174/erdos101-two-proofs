import ApertureBallast101
/- Package all size windows simultaneously over one stage-dependent signal. -/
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
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

def ledger (k:Nat) (δ:K) (P:Nat→K×K→Jet K) : Signal K:=fun n a b c d w=>
  let e:Quad K:=⟨a,b,c,d⟩
  Box (tiny K n) (pick k .D e - δ) ∧
    ∃m z,∀i:Role,i≠.D→Foot w.1 m z (pick k .D e) (pick k i e)
       (P n (pick k i e,w.1*pick k i e+w.2))

variable {P:Nat→K×K→Jet K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ledger_iff :
    shinesOn (ledger k δ P) n g w' e' ↔
    Box (tiny K n) (g (pick k .D e')-δ) ∧
    Flex k e' g (w' e').1 (fun i=>P n (g i,(w' e').1*g i+(w' e').2)) := by
  change ledger k δ P n _ _ _ _ _ ↔ _
  unfold ledger Flex
  change (Box _ (pick k .D (rowMap g e')-δ) ∧ ∃m z,∀i:Role,i≠.D→
    Foot (w' e').1 m z (pick k .D (rowMap g e')) (pick k i (rowMap g e'))
      (P n (pick k i (rowMap g e'),(w' e').1*pick k i (rowMap g e')+(w' e').2)))↔_
  simp only [rename_pick]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem one_inclined : inclined V k (ledger k δ P) δ :=
  fun _ _ _ _ h=>(ledger_iff.mp h).1

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem legible (r:Net.Shines t g h w') (a:∀e∈t,shinesOn (ledger k δ P) n g w' e) :
    Movable k t g w' := by
  refine ⟨fun i=>P n (g i,h i),?_⟩
  intro e he
  obtain ⟨_,m,z,j⟩:=ledger_iff.mp (a _ he)
  exact ⟨m,z,fun i hi=>by dsimp only; rw [r e he (pick k i e) (chosen _ e)];exact j i hi⟩

theorem launch_ledger (src:Supply V R δ k D) (l:Nat) :
    ∃P:K×K→Jet K,∀N,∃d:Snapshot V K,Raw d.s d.t d.x d.y d.z R ∧
      (∀e∈d.t,shinesOn (ledger k δ (fun _=>P)) l d.x d.z e) ∧
      N≤d.s.length ∧ d.s.length^2≤D*d.t.length := by
  obtain ⟨v,r⟩:=axiomOfChoice (fun n=>src n l)
  obtain ⟨J,h⟩:=axiomOfChoice (fun n=>(r n).2.2.2.1)
  obtain ⟨c,P,hp⟩:=fixed_jets v (fun n=>(r n).1) J
  refine ⟨P,?_⟩
  intro n
  have a:=(r n).1
  let g:=(v n).x
  let b:=fun i=>(v n).y i+c n
  let w:=rise (v n).z (c n)
  have y:=moved a (c n)
  refine ⟨⟨(v n).s,(v n).t,g,b,w⟩,y,?_,(r n).2.1,(r n).2.2.1⟩
  intro e he
  obtain ⟨m,z,p⟩:=h n e he
  apply ledger_iff.mpr
  refine ⟨(r n).2.2.2.2 e he,m,z,?_⟩
  intro i hi
  have f:=hp n (pick k i e) (incident_mem a.gr he (chosen _ e))
  have d : (v n).y (pick k i e)+c n=(w e).1*g (pick k i e)+(w e).2:=y.sh e he _ (chosen _ e)
  rw [d] at f
  change Foot (w e).1 m z (g (pick k .D e)) (g (pick k i e)) (P (g (pick k i e),(w e).1*g (pick k i e)+(w e).2))
  rw [f]
  exact p _ hi

theorem ledger_flow (src:Supply V R δ k D) : ∃P,Flow V R D (ledger k δ P) := by
  obtain ⟨P,h⟩:=axiomOfChoice (launch_ledger src)
  exact ⟨P,fun n l=>h l n⟩

end
end Aperture101.Motion
