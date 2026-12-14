import ApertureAir101
/- The ordinary five parameters stay free, and a seven-variable obstruction in each cyclic order propagates to all triples. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Harbor
open Census Pendulum Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A B:Ultra} {J:Deck V} {R:K}
  {F:Table K} {i j o:Role}
  {P Q:Nat→Prop} {l₀:List (Nat→K)} {u₀:Nat→ChartCoef K}
  {d h D:Nat} {L:Role→List (Nat→V→K)}

open Array101.Pipit (Calm Ceiling)
open Array101.Wave (Strong)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
namespace Fleet
variable (C:Fleet J R)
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
  apply (Run.reject w (P:=F) v ?_).elim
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
  apply (Run.reject w (P:=F) v ?_).elim
  intro B
  obtain ⟨N,_,g⟩:=sparse_curve law cg bar cp R B (m+m) i
  refine ⟨N,?_⟩
  intro n u e _ q
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ t=>t.2)))
    (g (C.raw n) u _ (screen m (f n)) (active_curve q.1))


theorem chart (d:Role):∃k:Nat,k<4 ∧ ∀p:Role,p≠d↔
    p=spinRole k .A ∨ p=spinRole k .B ∨ p=spinRole k .C:=by
  cases d
  · refine ⟨1,by decide,?_⟩
    intro i;cases i <;> simp [spinRole,go]
  · refine ⟨2,by decide,?_⟩
    intro i;cases i <;> simp [spinRole,go]
  · refine ⟨3,by decide,?_⟩
    intro i;cases i <;> simp [spinRole,go]
  refine ⟨0,by decide,?_⟩
  intro i;cases i <;> simp [spinRole]

theorem permutation {o k i j:Role} (a:i≠j) (b:i≠o) (c:j≠o) (u:i≠k) (v:j≠k) (z:o≠k)
    (p:Role) (q:p≠k):p=i ∨ p=j ∨ p=o:=by
  grind only [Role]

theorem five_all (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:J.Thick A) (i j o:Role) (a:i≠j) (b:i≠o) (c:j≠o):
    Free (fiber A J.board) [C.line A,C.intercept A,C.x₀ A i,C.x₀ A j,C.x₀ A o]:=by
  obtain ⟨d,r,s,t⟩:=Sundial.fourth i j o
  obtain ⟨k,_,h⟩:=chart d
  have m:=permutation a b c r s t
  have u:=m _ ((h _).mpr (.inl rfl))
  have v:=m _ ((h _).mpr (.inr (.inl rfl)))
  have z:=m _ ((h _).mpr (.inr (.inr rfl)))
  apply rank_transport (ground _ _) (C.five law cg bar cp w k) (by simp)
  intro x e;apply Gen.has;simp at e ⊢;grind only


def Fog (m:Nat) (x:V→K) (w:Quad V→K×K) (D:Pen K)
    (f:Nat→ChartCoef K) (e:Quad V):Prop:=
  ∀k:Nat,k<4→Census.Active m 7 (f k) ∧
    Mast.inspect k m (f k) x w (fun e=>D (w e).1) (fun e=>D (w e).2) e

variable {f:Nat→Nat→ChartCoef K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem obstruct (w:J.Thick A)
    (h:∀n,∀e∈J.t n,Fog m (C.x n) (C.w n) (C.speed n) (f n) e)
    (ch:Unramified K) (i j o:Role):¬Free (fiber A J.board)
    [C.line A,C.intercept A,C.rate A (C.line A),C.rate A (C.intercept A),
     C.x₀ A i,C.x₀ A j,C.x₀ A o]:=by
  obtain ⟨d,r,s,t⟩:=Sundial.fourth i j o
  obtain ⟨k,p,u⟩:=chart d
  let L:List (Nat→K):=[fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).1,
    fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).2,
    values (J:=J) C.x (spinRole k .C),values (J:=J) C.x (spinRole k .B),
    values (J:=J) C.x (spinRole k .A),
    fun n=>(C.w (J.board n) (J.row n)).1,fun n=>(C.w (J.board n) (J.row n)).2]
  have v:fault A J.board m L (fun n=>f n k):=by
    apply A.more w.rows
    intro n e
    exact h _ _ e k p
  intro a
  apply tied ch v
  apply rank_transport (ground _ _) a (by simp [L])
  intro z e
  apply Gen.has
  change z∈[C.rate A (C.line A),C.rate A (C.intercept A),
    C.x₀ A (spinRole k .C),C.x₀ A (spinRole k .B),C.x₀ A (spinRole k .A),C.line A,C.intercept A]
  have x:=(u i).mp r
  have y:=(u j).mp s
  have v:=(u o).mp t
  simp at e ⊢;grind only

end Fleet
end Harbor
end
end Aperture101.Motion
