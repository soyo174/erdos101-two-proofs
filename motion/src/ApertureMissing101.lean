import ApertureGrain101
/- At a generic edge every specified angle pair extends to some free seven-tuple. -/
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

def six (A:Ultra) (i j:Role):List (Cloud A K):=
  [C.line A,C.intercept A,C.rate A (C.line A),C.rate A (C.intercept A),C.x₀ A i,C.x₀ A j]

theorem six_free (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (parent:C.original d) (a:Best J (book J (C.logbook 1)) F A)
    (g:i≠j):Free (fiber A J.board) (C.six A i j):=by
  have h:Array101.Pipit.Board (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) 1
      (C.line A) (C.intercept A):=
    ⟨(characteristic K).cloud A,ground _ _,C.relay (characteristic K) a,
      C.rise_line a.ok,C.apart a.ok,C.positions law cg bar cp a.ok,C.fixed_base A⟩
  have r:=C.high law cg bar cp rp dp parent a.ok
  obtain ⟨o,l,n,_⟩:=Sundial.fourth i j j
  have u:=C.five_all law cg bar cp a.ok i j o g l n
  have b:=h.six g (Nat.le_refl _) (r _) (r _)
    (split_rank (l:=[C.line A,C.intercept A,C.x₀ A i,C.x₀ A j]) (r:=[C.x₀ A o]) h.base u).1
  apply rank_transport h.base b (by simp [six])
  intro i m;apply Gen.has;simp [six] at m ⊢;grind only

theorem reserve (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (parent:C.original d) (a:Best J (book J (C.logbook 1)) F A)
    (g:i≠j):∃o:Role,i≠o ∧ j≠o ∧ C.clear A i j o:=by
  have s:=C.six_free law cg bar cp rp dp parent a g
  obtain ⟨k,_,h⟩:=C.resistant law cg bar cp rp dp parent a.ok
  apply Classical.byContradiction
  intro no
  have all(p:Role):Dep (Gen (fiber A J.board) (C.six A i j)) (C.x₀ A p):=by
    by_cases e:i=p
    · subst p;apply native (Gen.base _ _);apply Gen.has;simp [six]
    by_cases f:j=p
    · subst p;apply native (Gen.base _ _);apply Gen.has;simp [six]
    exact Classical.byContradiction (fun n=>no ⟨p,e,f,Array101.Pipit.add_last (ground _ _) s n⟩)
  have bad:=Sundial.squeeze (r:=C.six A i j) h (ground _ _) (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact all _ | apply native (Gen.base _ _);apply Gen.has;simp [six])
  exact (show ¬7≤6 by decide) bad

end Fleet
end Harbor
end
end Aperture101.Motion
