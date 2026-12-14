import ApertureOrder101
/- A missing sevenfold extension forces every additional angle and the cross ratio to be transcendental. -/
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

def verse (i j o:Role) (x:V→K) (w:Quad V→K×K) (D:Pen K) (e:Quad V):List K:=
  [D (w e).1,D (w e).2,x (name o e),x (name j e),x (name i e),(w e).1,(w e).2]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem echo (f:Nat→ChartCoef K) (z:Nat→K)
    (e:A.p (fun n=>Rooted m (f (J.board n)) (z n)
      (verse i j o (C.x (J.board n)) (C.w (J.board n)) (C.speed (J.board n)) (J.row n))))
    (ch:Unramified K) (no:¬C.clear A i j o) (q:Free (fiber A J.board) (C.six A i j)):
    Arena (fiber A J.board) (C.six A i j) (Germ.mk A z):=by
  have b:Arena (fiber A J.board) (C.six A i j) (C.x₀ A o):=by
    apply Know.of_dep (ch.cloud A) (Gen.base _ _)
    exact Classical.byContradiction fun u=>no (Array101.Pipit.add_last (ground _ _) q u)
  let L:List (Nat→K):=[fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).1,
    fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).2,
    values (J:=J) C.x o,values (J:=J) C.x j,values (J:=J) C.x i,
    fun n=>(C.w (J.board n) (J.row n)).1,fun n=>(C.w (J.board n) (J.row n)).2]
  let H:=L.map (Germ.mk A)
  have v:Arena (fiber A J.board) H (Germ.mk A z):=
    Know.of_dep (ch.cloud A) (Gen.base _ _) (root_dep (L:=L) (τ:=J.board) (f:=f) (m:=m) ch e)
  apply Arena.absorb (Arena.sub _ _) _ v
  intro r t
  change r∈[C.rate A (C.line A),C.rate A (C.intercept A),C.x₀ A o,C.x₀ A j,C.x₀ A i,C.line A,C.intercept A] at t
  simp at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first |exact b |apply Arena.has;simp [six]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem check_cross {X:Role→K} (ne:∀i j:Role,i≠j→X i≠X j):
    CrossValue (X .A) (X .B) (X .C) (X .D) (1-Pendulum.cross X)⁻¹:=by
  have ab:=ne .A .B (by intro e;cases e)
  have ac:=ne .A .C (by intro e;cases e)
  have ad:=ne .A .D (by intro e;cases e)
  have bc:=ne .B .C (by intro e;cases e)
  have bd:=ne .B .D (by intro e;cases e)
  have cd:=ne .C .D (by intro e;cases e)
  refine ⟨ab,ac,ad,bc,bd,cd,?_⟩
  have ac' :=Field.mul_inv_cancel (show X .A-X .C≠0 by grind)
  have bd' :=Field.mul_inv_cancel (show X .B-X .D≠0 by grind)
  have v:(1-Pendulum.cross X)*((X .C-X .A)*(X .D-X .B))=(X .B-X .A)*(X .D-X .C):=by
    unfold Pendulum.cross Pendulum.ratio;grind
  have nz:1-Pendulum.cross X≠0:=by
    intro e
    rw [e] at v
    have a:X .B-X .A≠0:=by grind
    have d:X .D-X .C≠0:=by grind
    have h:=Field.mul_inv_cancel a
    have k:=Field.mul_inv_cancel d
    grind
  rw [← v]
  have h:=Field.mul_inv_cancel nz
  grind

end Fleet
end Harbor
end
end Aperture101.Motion
