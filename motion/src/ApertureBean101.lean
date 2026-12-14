import AperturePeat101
import PipitDouble101
/- A moving cross-ratio makes a seven-parameter relation cost at least four independent velocities. -/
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

theorem seven_clash (a:C.Slice A (2*k)) {L M:List (Cloud A K)}
    (h:carrier (C.rate A) (fiber A J.board) L M)
    (l:L.length<k) (m:M.length≤3)
    (points:∀i,C.x₀ A i∈L ∧ C.y₀ A i∈L):
    Free (fiber A J.board) [C.line A,C.intercept A,C.rate A (C.line A),
      C.rate A (C.intercept A),C.x₀ A .A,C.x₀ A .B,C.x₀ A .C]:=by
  apply Classical.byContradiction
  intro u
  have ch:Unramified (Cloud A K):=(characteristic K).cloud A
  have b:=ground (K:=K) A J.board
  have f:Free (fiber A J.board) [C.line A,C.intercept A,C.x₀ A .A,C.x₀ A .B,C.x₀ A .C]:=
    a.independent 0
  have g:Free (fiber A J.board) [C.line A,C.intercept A,C.x₀ A .B,C.x₀ A .A,C.x₀ A .C]:=
    rank_transport b f (by simp) (fun _ e=>Gen.has _ (by simp at *;grind))
  have v:¬Free (fiber A J.board) [C.line A,C.intercept A,C.rate A (C.line A),
      C.rate A (C.intercept A),C.x₀ A .B,C.x₀ A .A,C.x₀ A .C]:=fun t=>
    u (rank_transport b t (by simp) (fun _ e=>Gen.has _ (by simp at *;grind)))
  have z (i j:Role):=Array101.Pipit.twice (i:=i) (j:=j) (o:=.C) ch b a.relay (C.rise_line a.thick) (C.apart a.thick)
    (C.changing a.thick) a.pos (C.fixed_base A) (k:=k) (Nat.le_refl _)
  have p:=four_cost ch b (C.fixed_base A) h (points .A).1 (points .A).2
    (points .B).1 (points .B).2
    (z .A .B (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) f u)
    (z .B .A (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) g v) (by
      intro P e
      obtain ⟨Q,q,c,d⟩:=a.send .B .A (by intro h;cases h) P e
      exact ⟨Q,q,fun _ j=>c _ (Array101.Pipit.inside (by omega) _ _ _ j),
        fun _ j=>d _ (Array101.Pipit.inside (by omega) _ _ _ j)⟩)
  have := Nat.mul_le_mul_left k m
  omega

end Run
end Pendulum

end
end Aperture101.Motion
