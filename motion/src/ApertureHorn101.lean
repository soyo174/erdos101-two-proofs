import ApertureLime101
/- Read the line coefficients inside the fixed support's field and retain the specialized nonzero witness. -/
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
open Array101.Wave (Strong)
variable {σ:List V} {B:List (Quad V)} {X' Y':Nat→V→K} {W':Nat→Quad V→K×K}
  {F:Nat→ChartCoef K} {e':Quad V}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reads (q:Base S) (a:S x) (b:S y) (c:S u) (d:S v) (f:x≠u)
    (j:y=s*x+t) (k:v=s*u+t):S s ∧ S t:=by
  have g:x-u≠0:=by grind
  have r:s=(y-v)*(x-u)⁻¹:=by
    have n:=Field.mul_inv_cancel g
    grind
  have p:S s:=r.symm ▸ q.mul (q.sub b d) (q.inv (q.sub a c) g)
  have w:t=y-s*x:=by grind
  exact ⟨p,w.symm ▸ q.sub b (q.mul p a)⟩

theorem row_inside {T':Cloud A K→Prop} (a:A.p (fun n=>Raw σ B (X' n) (Y' n) (W' n) R))
    (b:Base T') (p:∀i∈σ,T' (Germ.lift A X' i) ∧ T' (Germ.lift A Y' i)) (j:e'∈B):
    ∀v∈row5 0 (Germ.lift A X') (lift₂ A W') e',T' v:=by
  have q:Diagram σ B (Germ.lift A X') (Germ.lift A Y') (lift₂ A W'):=
    Motion.carried (A.more a (fun _ r e u i=>⟨designate r.gr i _ u,r.sh e u _ (chosen i e)⟩))
  have v:=q e' j .A
  have w:=q e' j .B
  have h:=q e' j .C
  have d:Germ.lift A X' (name .A e')≠Germ.lift A X' (name .B e'):=by
    apply (diff_iff A _ _).mpr
    exact A.more a (fun n r=>by
      have u:=gap_apart r.gp j (q:=.A) (l:=.B) (by intro e;cases e)
      grind)
  have k:=reads b (p _ v.1).1 (p _ v.1).2 (p _ w.1).1 (p _ w.1).2 d v.2 w.2
  intro x e
  simp only [row5,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact (p _ h.1).1
  · exact (p _ w.1).1
  · exact (p _ v.1).1
  · exact k.1
  · exact k.2

namespace Run
variable (C:Run J R)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem transport (a:A.p (fun n=>Chart m (X' n) (Y' n) (W' n)
      (C.speed (J.board n)) (F (J.board n)) e')):
    Binds m (fun i=>Germ.mk A (fun n=>F (J.board n) i))
      (C.rate A (lift₂ A W' e').1) (C.rate A (lift₂ A W' e').2)
      (row5 0 (Germ.lift A X') (lift₂ A W') e'):=by
  exact carried (τ:=J.board) (f:=F)
    (x:=fun n=>C.speed (J.board n) (W' n e').1)
    (y:=fun n=>C.speed (J.board n) (W' n e').2)
    (L:=[fun n=>X' n e'.c,fun n=>X' n e'.b,fun n=>X' n e'.a,
      fun n=>(W' n e').1,fun n=>(W' n e').2]) a

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem constrained (ch:Unramified K) {N d M:Nat} (h:passing C A (Packet R m d N M) F):
    ¬Free (fiber A J.board) [C.line A,C.intercept A,C.rate A (C.line A),
      C.rate A (C.intercept A),C.x₀ A .A,C.x₀ A .B,C.x₀ A .C]:=by
  let L:List (Nat→K):=[fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).1,
    fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).2,
    values (J:=J) C.x .C,values (J:=J) C.x .B,values (J:=J) C.x .A,
    fun n=>(C.w (J.board n) (J.row n)).1,fun n=>(C.w (J.board n) (J.row n)).2]
  have v:fault A J.board m L F:=by
    apply A.more h
    intro n g
    obtain ⟨s,t,j,_,_,_,_,_,r⟩:=g
    exact Binds.valid (r _ j)
  intro u
  apply tied ch v
  apply rank_transport (ground _ _) u (by simp [L])
  intro i g
  apply Gen.has
  change i∈[C.rate A (C.line A),C.rate A (C.intercept A),
    C.x₀ A .C,C.x₀ A .B,C.x₀ A .A,C.line A,C.intercept A]
  simp at g ⊢
  grind

end Run
end Pendulum

end
end Aperture101.Motion
