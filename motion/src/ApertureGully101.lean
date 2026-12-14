import ApertureBallad101
/- A bound valid for a polynomially constrained missing coordinate or cross-ratio, including multiple roots. -/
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

def observed (p:Role) (b:Bool) (x:Role→K):K:=if b then Pendulum.cross x else x p

def duet (m:Nat) (i j o p:Role) (b:Bool):Test (ChartCoef K×ChartCoef K) V K:=
  fun x _ w D f e=>voice m i j o x w D f.1 e ∧
    Rooted m f.2 (observed p b (fun i=>x (name i e))) (verse i j o x w D e)

theorem paired (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:0≤R) (dp:0<d) (B m:Nat) {p:Role} (b:Bool)
    (ij:i≠j) (io:i≠o) (ip:i≠p) (jo:j≠o) (jp:j≠p) (op:o≠p):
    Scant (V:=V) R d B (duet m i j o p b):=by
  apply Classical.byContradiction
  intro h
  let G:=fun n=>choice (collect h n)
  let C:=running G
  let J:=layout G
  obtain ⟨A,F,a⟩:=attain J (book J (C.logbook 1))
  have parent:C.original d:=fun n=>⟨(G n).E,(G n).original⟩
  obtain ⟨q,y,z,u⟩:=C.reserve law cg bar cp rp dp parent a ij
  have d₀:=C.six_free law cg bar cp rp dp parent a ij
  have k:¬C.clear A i j o:=C.block (m:=m) a.ok (fun n=>(G n).z.1)
    (fun n _ e=>((G n).seen _ e).1) (characteristic K)
  rcases show o=q ∨ p=q by grind only [Role] with e|e
  · exact k (e.symm ▸ u)
  let z':Nat→K:=fun n=>observed p b (fun l=>(G (J.board n)).x (name l (J.row n)))
  let T:=Arena (fiber A J.board) (C.six A i j)
  have ch:Unramified (Cloud A K):=(characteristic K).cloud A
  have v:T (Germ.mk A z'):=C.echo (m:=m) (fun n=>(G n).z.2) z'
    (A.more a.ok.rows (fun n l=>((G _).seen _ l).2)) (characteristic K) k d₀
  have r:T (C.x₀ A o):=Know.of_dep ch (Gen.base _ _)
    (Classical.byContradiction fun g=>k (Array101.Pipit.add_last (ground _ _) d₀ g))
  have base:Base T:=Know.base _
  have t:T (C.x₀ A p):=by
    cases b
    · exact v
    have h':T (Pendulum.cross (C.x₀ A)):=v
    have c:T (1-Pendulum.cross (C.x₀ A))⁻¹:=by
      by_cases z:1-Pendulum.cross (C.x₀ A)=0
      · rw [z,Field.inv_zero];exact base.zero
      exact base.inv (base.sub base.one h') z
    apply Sundial.complete_three (check_cross (C.apart a.ok)) base c ij io jo _ _ r
    · apply Arena.has;simp [six]
    apply Arena.has;simp [six]
  have b:Free (fiber A J.board) (C.six A i j++[C.x₀ A p]):=e.symm ▸ u
  exact Array101.Pipit.remove_last (ground _ _) b (Know.dep ch (Gen.base _ _) t)

end Fleet
end Harbor
end
end Aperture101.Motion
