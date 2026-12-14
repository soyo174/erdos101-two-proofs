import ApertureDune101
/- The five ordinary incidence parameters stay free over all moving parameters in the same edge model. -/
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

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
namespace Run
variable (C:Run J R)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reject (w:J.Thick A) {P:Nat→Quad V→Prop}
    (h:A.p (fun n=>P (J.board n) (J.row n)))
    (f:∀B:Nat,∃N:Nat,∀n,N≤(J.s n).length→∀e∈J.t n,P n e→
      B*count (J.t n) (P n)<(J.s n).length^2):False:=by
  obtain ⟨B,l⟩:=w.frequently h
  obtain ⟨N,t⟩:=f B
  obtain ⟨n,a,b⟩:=l N
  have u:(J.s n).length^2≤B*count (J.t n) (P n):=by
    refine Nat.le_trans b (Nat.mul_le_mul_left _ (count_mono _ ?_))
    intro e he m
    simpa only [Deck.board,Deck.row,J.recover n e he] using m
  have v:0<(J.s n).length^2:=Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (J.dec n))
  have z:0<count (J.t n) (P n):=Nat.pos_of_ne_zero (by
    intro r;rw [r,Nat.mul_zero] at u;omega)
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos
    (show 0<(Array101.Hol.select (J.t n) (P n)).length from z)
  have p:=Array101.Abel.selected.mp m
  exact Nat.not_lt_of_le u (t n (Nat.le_trans a (Nat.le_of_lt (J.dec n))) e p.1 p.2)

theorem five (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:J.Thick A) (k:Nat):
    Free (fiber A J.board) [C.line A,C.intercept A,C.x₀ A (spinRole k .A),
      C.x₀ A (spinRole k .B),C.x₀ A (spinRole k .C)]:=by
  let a:=values (J:=J) C.x (spinRole k .A)
  let b:=values (J:=J) C.x (spinRole k .B)
  let c:=values (J:=J) C.x (spinRole k .C)
  let s (n:Nat):=(C.w (J.board n) (J.row n)).1
  let t (n:Nat):=(C.w (J.board n) (J.row n)).2
  let L:=[c,b,a,s,t]
  by_cases h:Untied (fiber A J.board) (L.map (Germ.mk A))
  · have e:Free (fiber A J.board) [C.intercept A,C.line A,C.x₀ A (spinRole k .A),
        C.x₀ A (spinRole k .B),C.x₀ A (spinRole k .C)]:=Untied.free (ground _ _) h
    apply rank_transport (ground A J.board) e (by simp)
    intro z m
    exact Gen.has _ (by simp at *;grind)
  obtain ⟨m,f,v⟩:=expose h
  let F (n:Nat) (e:Quad V):=Valid m (f n) (row5 k (C.x n) (C.w n) e)
  apply (reject w (P:=F) v ?_).elim
  intro B
  obtain ⟨N,_,g⟩:=sparse_row law cg bar cp R B k m
  refine ⟨N,?_⟩
  intro n u e _ q
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ t=>t.2)))
    (g (C.raw n) u m (Nat.le_refl _) (f n) q.1)

theorem positions (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:J.Thick A) (i:Role):Free (fiber A J.board) [C.x₀ A i,C.y₀ A i]:=by
  let L:=[values (J:=J) C.x i,values (J:=J) C.y i]
  by_cases h:Untied (fiber A J.board) (L.map (Germ.mk A))
  · have e:Free (fiber A J.board) [C.y₀ A i,C.x₀ A i]:=Untied.free (ground _ _) h
    exact rank_transport (r:=[C.x₀ A i,C.y₀ A i]) (ground _ _) e (by simp)
      (fun a h=>Gen.has _ (by simp at *;grind))
  obtain ⟨m,f,v⟩:=expose h
  let F (n:Nat) (e:Quad V):=Valid m (f n) [C.x n (name i e),C.y n (name i e)]
  apply (reject w (P:=F) v ?_).elim
  intro B
  obtain ⟨N,_,g⟩:=sparse_curve law cg bar cp R B (m+m) i
  refine ⟨N,?_⟩
  intro n u e _ q
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ t=>t.2)))
    (g (C.raw n) u _ (screen m (f n)) (active_curve q.1))

structure Slice (A:Ultra) (m:Nat):Prop where
  thick:J.Thick A
  relay:Relay (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) m
  sep:∀i j:Role,i≠j→Separate (fiber A J.board) (C.card A i) (C.card A j)
  send:∀i j:Role,i≠j→Whistle (fiber A J.board)
      (steps (C.rate A) (C.x₀ A i) (C.y₀ A i) (m+1))
      (steps (C.rate A) (C.x₀ A j) (C.y₀ A j) (m+1))
  independent:∀k:Nat,Free (fiber A J.board) [C.line A,C.intercept A,
    C.x₀ A (spinRole k .A),C.x₀ A (spinRole k .B),C.x₀ A (spinRole k .C)]
  pos:∀i,Free (fiber A J.board) [C.x₀ A i,C.y₀ A i]
  growth:∀k:Nat,2*k≤m→∀i,Rise (C.rate A) (fiber A J.board) (C.x₀ A i) (C.y₀ A i) k
  ranks:∀i,∀l:List (Cloud A K),l.length≤m→¬(∀j:Nat,j≤m→
    Dep (Gen (fiber A J.board) l) (power (C.rate A) (C.x₀ A i) j) ∧
    Dep (Gen (fiber A J.board) l) (power (C.rate A) (C.y₀ A i) j))

theorem sample (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (m:Nat) (e:2≤m):∃A:Ultra,C.Slice A m:=by
  obtain ⟨A,w,r,s,t⟩:=C.choose_row (characteristic K) m e
  have p:=C.positions law cg bar cp w
  have ch:Unramified (Cloud A K):=(characteristic K).cloud A
  refine ⟨A,w,r,s,t,C.five law cg bar cp w,p,?_,?_⟩
  · intro k h i
    exact rises ch (ground _ _) r (C.rise_line w) (C.apart w) (C.changing w) i (p i)
      (C.fixed_base A) h
  intro i l q a
  exact Nat.not_lt_of_le q (rank ch (every ch (ground _ _) r (C.rise_line w) (C.apart w)
    (C.changing w) i (p i)) a)

end Run
end Pendulum

end
end Aperture101.Motion
