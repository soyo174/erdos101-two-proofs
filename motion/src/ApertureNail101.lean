import ApertureGully101
/- On a row witnessing sevenfold dependence, the six original physical quantities must be free. -/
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

theorem transfer (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:0≤R) (dp:0<d)
    (parent:C.original d) (a:Best J (book J (C.logbook 1)) F A)
    (ij:i≠j) (io:i≠o) (jo:j≠o) (k:¬C.clear A i j o)
    {p:Role} (ip:i≠p) (jp:j≠p) (op:o≠p):
    Free (fiber A J.board)
    [C.line A,C.intercept A,C.x₀ A i,C.x₀ A j,C.x₀ A o,C.x₀ A p]:=by
  obtain ⟨q,y,z,u⟩:=C.reserve law cg bar cp rp dp parent a ij
  rcases show o=q ∨ p=q by grind only [Role] with e|e
  · exact False.elim (k (e.symm ▸ u))
  have up:Free (fiber A J.board) (C.six A i j++[C.x₀ A p]):=e.symm ▸ u
  have d₀:=C.six_free law cg bar cp rp dp parent a ij
  let T:=Arena (fiber A J.board) (C.six A i j)
  have ch:Unramified (Cloud A K):=(characteristic K).cloud A
  have r:T (C.x₀ A o):=Know.of_dep ch (Gen.base _ _)
    (Classical.byContradiction fun g=>k (Array101.Pipit.add_last (ground _ _) d₀ g))
  apply Array101.Pipit.add_last (ground _ _) (C.five_all law cg bar cp a.ok i j o ij io jo)
  intro bad
  apply Array101.Pipit.remove_last (ground _ _) up
  apply Know.dep ch (Gen.base _ _)
  apply Arena.absorb (Arena.sub _ _) _ (Know.of_dep ch (Gen.base _ _) bad)
  intro x e
  simp at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  all_goals first |exact r |apply Arena.has;simp [six]

def physical (m:Nat) (i j o p:Role):Test (ChartCoef K×ChartCoef K) V K:=
  fun x _ w D f e=>voice m i j o x w D f.1 e ∧
    Valid m f.2 [x (name p e),x (name o e),x (name j e),x (name i e),(w e).1,(w e).2]

theorem six_cut (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:0≤R) (dp:0<d) (B m:Nat) {p:Role}
    (ij:i≠j) (io:i≠o) (ip:i≠p) (jo:j≠o) (jp:j≠p) (op:o≠p):
    Scant (V:=V) R d B (physical m i j o p):=by
  apply Classical.byContradiction
  intro h
  let G:=fun n=>choice (collect h n)
  let C:=running G
  let J:=layout G
  obtain ⟨A,F,a⟩:=attain J (book J (C.logbook 1))
  have parent:C.original d:=fun n=>⟨(G n).E,(G n).original⟩
  have k:¬C.clear A i j o:=C.block (m:=m) a.ok (fun n=>(G n).z.1)
    (fun n _ e=>((G n).seen _ e).1) (characteristic K)
  have t:=C.transfer law cg bar cp rp dp parent a ij io jo k ip jp op
  let L:List (Nat→K):=[values (J:=J) C.x p,values (J:=J) C.x o,
    values (J:=J) C.x j,values (J:=J) C.x i,
    fun n=>(C.w (J.board n) (J.row n)).1,fun n=>(C.w (J.board n) (J.row n)).2]
  have u:fault A J.board m L (fun n=>(G n).z.2):=
    A.more a.ok.rows (fun n l=>((G _).seen _ l).2)
  apply tied (characteristic K) u
  apply rank_transport (ground _ _) t (by simp [L])
  intro z e
  apply Gen.has
  change z∈[C.x₀ A p,C.x₀ A o,C.x₀ A j,C.x₀ A i,C.line A,C.intercept A]
  simp at e ⊢;grind only

end Fleet
end Harbor
end
end Aperture101.Motion
