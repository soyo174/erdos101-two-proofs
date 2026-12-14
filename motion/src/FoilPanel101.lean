import FoilSpan101
namespace Array101.Foil
open Array101.Sail Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open Array101.Abel (cntCap selected cntSplit charge box cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V E K H : Type}
  {s : List V} {t l r : List E} {a b c j : E → V} {u v : V → K}
  {n d k m h p J I B N : Nat}
variable {x y:V→K} {w:E→K×K} {e f:E} {X Y:K}
variable [Field K]

variable {p q:V→Pair K} {i z:V}
def alignAt (p q:V→Pair K) (i j:V) := cross (dif (p i) (p j)) (dif (q i) (q j))=0

def foil (p q:V→Pair K) : Panel V K:=
  [(fun i=>cross (p i) (q i),fun _=>1),(fun _=>1,fun j=>cross (p j) (q j)),
  (fun i=>(p i).2,fun j=>(q j).1),(fun i=>(q i).1,fun j=>(p j).2),
  (fun i=>0-(p i).1,fun j=>(q j).2),(fun i=>0-(q i).2,fun j=>(p j).1)]

theorem alignAt.cost_iff : alignAt p q i z ↔ cost i z (foil p q)=0:=by
  simp only [foil,cost,alignAt,cross,dif];grind

theorem alignAt.flip (h:alignAt p q i z):alignAt p q z i:=by
  unfold alignAt cross dif at *
  grind

theorem rectangle (z:Ready s t a b c) (den:s.length^2≤d*t.length) (np:0<s.length)
    (hit:∀e∈t,alignAt p q (a e) (b e)) :
    ∃l:List E,l.Sublist t ∧ s.length^2≤dues 6 d*l.length ∧ wall l a b (alignAt p q):=by
  rw [Nat.pow_two] at den ⊢
  obtain ⟨l,m,big,u⟩:=block_out 6 z den np (foil p q) rfl
    (fun e he=>alignAt.cost_iff.mp (hit e he))
  exact ⟨l,m,big,fun e he f hf=>alignAt.cost_iff.mpr (u _ he _ hf)⟩

def toll (d:Nat):=dues 6 (dues 6 (dues 6 d))

theorem triangle (z:Ready s t a b c) (den:s.length^2≤d*t.length) (np:0<s.length)
    (ab:∀e∈t,alignAt p q (a e) (b e))
    (ac:∀e∈t,alignAt p q (a e) (c e))
    (bc:∀e∈t,alignAt p q (b e) (c e)) :
    ∃l:List E,l.Sublist t ∧ s.length^2≤toll d*l.length ∧ wall l a b (alignAt p q) ∧
    wall l a c (alignAt p q) ∧ wall l b c (alignAt p q) := by
  have u:Ready s t a c b:=⟨z.nd,z.ka,z.kc,z.kb,z.ac,z.ab,
    fun e he f hf h g=>z.bc _ he _ hf g h⟩
  have v:Ready s t b c a:=⟨z.nd,z.kb,z.kc,z.ka,z.bc,
    fun e he f hf h g=>z.ab _ he _ hf g h,fun e he f hf h g=>z.ac _ he _ hf g h⟩
  obtain ⟨l,ll,f,abad⟩:=rectangle z den np ab
  obtain ⟨r,rr,g,acad⟩:=rectangle (u.cut ll) f np (fun e h=>ac _ (ll.subset h))
  obtain ⟨L,M,G,bcad⟩:=rectangle (v.cut (rr.trans ll)) g np (fun e h=>bc _ ((rr.trans ll).subset h))
  have h:=(M.trans rr).subset
  exact ⟨_,(M.trans rr).trans ll,G,fun _ i _ j=>abad _ (h i) _ (h j),
    fun _ i _ j=>acad _ (M.subset i) _ (M.subset j),bcad⟩

end
end Array101.Foil
#print axioms Array101.Foil.triangle