import ApertureBastion101
import FluxRows101
/- A frozen role may be tested against any linear transform of the other jet's monomial coefficients over the field of pivots. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian hiding keys
open Array101.Spur (mon dot row keys pair_left dual node block)
open Array101.Flux (Test Step Slab)
variable {P Q:Jet K} {φ ψ:K→K}

structure Component (S:K→Prop) (φ:K→K):Prop where
  sub:∀u v,φ (u-v)=φ u-φ v
  factor:∀u v,S u→φ (u*v)=u*φ v

theorem Component.zero (h:Component S φ) : φ 0=0:=by
  have a:=h.sub 0 0;grind

theorem Component.add (h:Component S φ) (x y:K):φ (x+y)=φ x+φ y:=by
  have a:=h.sub (x+y) y;grind

theorem Component.onDot (h:Component S φ) (r:List I) (f g:I→K) (p:∀i,S (g i)):
    φ (dot r f g)=dot r (fun i=>φ (f i)) g:=by
  induction r with
  | nil=>exact h.zero
  | cons i r ih=>
    rw [dot,dot,h.add,ih,CommSemiring.mul_comm (f i),h.factor _ _ (p i),CommSemiring.mul_comm (g i)]

def Transfer (S:K→Prop) (x y:K) (P:Jet K) (z w:K) (Q:Jet K):=
   ∀φ,Component S φ→Test x y P φ z w Q

theorem BaseMon (s:Base S) (a:S x) (b:S y)
    (c:S P.dx) (d:S P.dy) (e:S P.ax) (f:S P.ay) (i:Array101.Spur.Key):S (mon x y P i):=by
  unfold mon
  apply s.mul
  · cases i.1 <;> simp only [node]
    exact s.one
    exact c
    exact d
    exact e
    exact f
    exact s.mul c c
    exact s.mul c d
    exact s.mul d d
  cases i.2 <;> simp only [block]
  exact s.one
  exact a
  exact b
  exact s.mul a a
  exact s.mul a b
  exact s.mul b b

theorem test_pivot (s:Base S) (a:S x) (b:S y)
    (c:S P.dx) (d:S P.dy) (e:S P.ax) (f:S P.ay) (g:pair x y P z w Q=0):
    Transfer S x y P z w Q:=by
  intro φ h
  unfold Test
  rw [←h.onDot keys (dual z w Q) (mon x y P) (BaseMon s a b c d e f),←pair_left,g,h.zero]

variable {A:Ultra} {M:Nat→Board V K} {E:Nat→CapAD101.Quad V} {i₀ j₀:Role}

theorem dot_natural (A:Ultra) (l:List I) (f:I→Cloud A K) (g:Nat→I→K):
    dot l f (fun i=>mk A (fun n=>g n i))=
      mk A (fun n=>dot l (fun i=>rep A (f i) n) (g n)):=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    rw [dot,ih]
    conv =>lhs;lhs;lhs;rw [← rep_eq A (f i)]
    rfl

theorem row_natural (A:Ultra) (M:Nat→Board V K) (E:Nat→CapAD101.Quad V) (k:Nat) (i:Role):
    mon (freeze A M E k i) (north A M E k i) (collate A M E k i)=
      (fun j=>mk A (fun n=>row k (M n).x (M n).y (M n).j i (E n) j)):=by
  funext j;rcases j with ⟨j,m⟩;cases j <;> cases m <;> rfl

theorem dot_iff (A:Ultra) (M:Nat→Board V K) (E:Nat→CapAD101.Quad V) (k:Nat) (i:Role)
    (f:Array101.Spur.Key→Cloud A K):
    dot keys f (mon (freeze A M E k i) (north A M E k i) (collate A M E k i))=0 ↔
      A.p (fun n=>dot keys (fun j=>rep A (f j) n)
        (row k (M n).x (M n).y (M n).j i (E n))=0):=by
  rw [row_natural,dot_natural A _ _ (fun n=>row k (M n).x (M n).y (M n).j i (E n))]
  exact agree_iff _ _ (fun _=>0)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {cp:Supremum K} {D:Nat} {R:K} {F:Nat→CapAD101.Quad V}

theorem at_pivots (A:Ultra) (g:∀n,Drawn cp k D n R (M n) (E n))
    (i j:Role) (hi:i≠.D) (hj:j≠.D) (ij:i≠j)
    (h:A.p (fun n=>F n∈(M n).piv i)):
    Transfer (storage A cp M k)
      (freeze A M F k i) (north A M F k i) (collate A M F k i)
      (freeze A M E k j) (north A M E k j) (collate A M E k j):=by
  let P n:=(M n).j (Array101.Sail.pick k i (F n))
  have h₀:storage A cp M k (freeze A M F k i) ∧ storage A cp M k (north A M F k i):=
    records_hold cp (m:=576) (A.more h (fun n m=>⟨(M n).register k i m
      (List.mem_cons_self ..),(g n).toReady.tape_size⟩))
  have h₁:storage A cp M k (mk A (fun n=>(P n).dx)) ∧ storage A cp M k (mk A (fun n=>(P n).dy)):=
    records_hold cp (m:=576) (A.more h (fun n m=>⟨(M n).register k i m
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)),(g n).toReady.tape_size⟩))
  have h₂:storage A cp M k (mk A (fun n=>(P n).ax)) ∧ storage A cp M k (mk A (fun n=>(P n).ay)):=
    records_hold cp (m:=576) (A.more h (fun n m=>⟨(M n).register k i m
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),(g n).toReady.tape_size⟩))
  apply test_pivot (P:=collate A M F k i) (records_base A cp (diary M k)) h₀.1 h₀.2 h₁.1 h₁.2 h₂.1 h₂.2
  let a n:=(Array101.Sail.pick k i (F n))
  let b n:=(Array101.Sail.pick k j (E n))
  apply (agree_iff A (fun n=>pair ((M n).x (a n)) ((M n).y (a n)) ((M n).j (a n))
      ((M n).x (b n)) ((M n).y (b n)) ((M n).j (b n))) (fun _=>0)).mpr
  exact A.more h (fun n m=>(g n).net.across i j hi hj ij _ ((g n).net.sub i |>.subset m) _ (g n).em)

theorem transfer (A:Ultra) (g:∀n,Drawn cp k D n R (M n) (E n))
    (i j:Role) (hi:i≠.D) (hj:j≠.D) (ij:i≠j):
    Transfer (storage A cp M k)
      (freeze A M E k i) (north A M E k i) (collate A M E k i)
      (freeze A M E k j) (north A M E k j) (collate A M E k j):=by
  intro f l
  let W:=fun h=>f (dual (freeze A M E k j) (north A M E k j) (collate A M E k j) h)
  let G n:=(fun h=>rep A (W h) n)
  let B (n:Nat) (e:CapAD101.Quad V):=dot keys (G n)
    (row k (M n).x (M n).y (M n).j i e)
  apply (dot_iff A M E k i W).mpr
  rcases A.side (fun n=>B n (E n)=0) with q|q
  · exact q
  have c:=A.more q (Q:=fun n=>∃e,e∈(M n).piv i ∧ B n e≠0) (by
    intro n o
    apply Classical.byContradiction
    intro a
    exact o ((g n).net.project i (G n) (fun e m=>Classical.byContradiction
      (fun v=>a ⟨e,m,v⟩)) _ (g n).em))
  obtain ⟨F,r⟩:=A.get (E 0) _ c
  have z:=(dot_iff A M F k i W).mp
    (at_pivots A g i j hi hj ij (A.more r (fun _ m=>m.1)) f l)
  exact False.elim (A.no (A.more (A.both r z) (fun _ v=>v.1.2 v.2)))

end
end Aperture101.Motion
