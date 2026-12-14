import ApertureMissing101
/- Every pair of distinct sevenfold polynomial constraints has uniformly sparse simultaneous support. -/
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

def voice (m:Nat) (i j o:Role) (x:V→K) (w:Quad V→K×K)
    (D:Pen K) (f:ChartCoef K) (e:Quad V):Prop:=
  Valid m f [D (w e).1,D (w e).2,x (name o e),x (name j e),x (name i e),(w e).1,(w e).2]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem block (w:J.Thick A) (f:Nat→ChartCoef K)
    (h:∀n,∀e∈J.t n,voice m i j o (C.x n) (C.w n) (C.speed n) (f n) e)
    (ch:Unramified K):¬C.clear A i j o:=by
  let L:List (Nat→K):=[fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).1,
    fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).2,
    values (J:=J) C.x o,values (J:=J) C.x j,values (J:=J) C.x i,
    fun n=>(C.w (J.board n) (J.row n)).1,fun n=>(C.w (J.board n) (J.row n)).2]
  have u:fault A J.board m L f:=A.more w.rows (fun _ e=>h _ _ e)
  intro a
  apply tied ch u
  apply rank_transport (ground _ _) a (by simp [L])
  intro z e
  apply Gen.has
  change z∈[C.rate A (C.line A),C.rate A (C.intercept A),C.x₀ A o,C.x₀ A j,C.x₀ A i,C.line A,C.intercept A]
  simp at e ⊢;grind only

def twin (m:Nat) (i j o p:Role):Test (ChartCoef K×ChartCoef K) V K:=
  fun x _ w D f e=>voice m i j o x w D f.1 e ∧ voice m i j p x w D f.2 e

theorem double_cut (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:0≤R) (dp:0<d) (B m:Nat) {p:Role}
    (ij:i≠j) (io:i≠o) (ip:i≠p) (jo:j≠o) (jp:j≠p) (op:o≠p):
    Scant (V:=V) R d B (twin m i j o p):=by
  apply Classical.byContradiction
  intro h
  let G:=fun n=>choice (collect h n)
  let C:=running G
  obtain ⟨A,F,a⟩:=attain (layout G) (book (layout G) (C.logbook 1))
  have parent:C.original d:=fun n=>⟨(G n).E,(G n).original⟩
  obtain ⟨q,y,z,u⟩:=C.reserve law cg bar cp rp dp parent a ij
  rcases show o=q ∨ p=q by grind only [Role] with rfl|rfl
  · exact C.block (m:=m) a.ok (fun n=>(G n).z.1) (fun n _ e=>((G n).seen _ e).1)
      (characteristic K) u
  exact C.block (m:=m) a.ok (fun n=>(G n).z.2) (fun n _ e=>((G n).seen _ e).2)
    (characteristic K) u

end Fleet
end Harbor
end
end Aperture101.Motion
