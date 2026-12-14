import ApertureAltar101
import ApertureHam101
import MeadowFinish101
/- Finite polynomial cuts force at least one sevenfold free triple in a thick chart. -/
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

theorem no_carrier (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (R:K):denied V R:=
  Array101.Meadow.refute law cg bar cp (Borsuk.ham cp) R

def crest (k:Nat) : List (Nat→K):=[fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).1,
    fun n=>C.speed (J.board n) (C.w (J.board n) (J.row n)).2,
    values (J:=J) C.x (spinRole k .C),values (J:=J) C.x (spinRole k .B),
    values (J:=J) C.x (spinRole k .A),
    fun n=>(C.w (J.board n) (J.row n)).1,fun n=>(C.w (J.board n) (J.row n)).2]

def clear (A:Ultra) (i j o:Role):Prop:=Free (fiber A J.board)
    [C.line A,C.intercept A,C.rate A (C.line A),C.rate A (C.intercept A),
     C.x₀ A i,C.x₀ A j,C.x₀ A o]

theorem resistant (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (parent:C.original d) (w:J.Thick A):
    ∃k:Nat,k<4 ∧ C.clear A (spinRole k .A) (spinRole k .B) (spinRole k .C):=by
  apply Classical.byContradiction
  intro h
  have v(k:Nat) (g:k<4):¬Untied (fiber A J.board) ((C.crest k).map (Germ.mk A)):=by
    intro a
    have u:=Untied.free (l:=((C.crest k).map (Germ.mk A)).reverse) (ground A J.board)
      (by simpa using a)
    apply h
    refine ⟨k,g,?_⟩
    apply rank_transport (ground _ _) u (by simp [crest])
    intro z e
    apply Gen.has
    rw [List.mem_reverse] at e
    change z∈[C.rate A (C.line A),C.rate A (C.intercept A),
      C.x₀ A (spinRole k .C),C.x₀ A (spinRole k .B),C.x₀ A (spinRole k .A),C.line A,C.intercept A] at e
    simp at e ⊢;grind only
  obtain ⟨a,p₀,v₀⟩:=Census.expose (v 0 (by decide))
  obtain ⟨b,p₁,v₁⟩:=Census.expose (v 1 (by decide))
  obtain ⟨c,p₂,v₂⟩:=Census.expose (v 2 (by decide))
  obtain ⟨e,p₃,v₃⟩:=Census.expose (v 3 (by decide))
  let m:=a+b+c+e
  obtain ⟨f₀,y₀⟩:=enlarge (n:=m) v₀ (by unfold m;omega)
  obtain ⟨f₁,y₁⟩:=enlarge (n:=m) v₁ (by unfold m;omega)
  obtain ⟨f₂,y₂⟩:=enlarge (n:=m) v₂ (by unfold m;omega)
  obtain ⟨f₃,y₃⟩:=enlarge (n:=m) v₃ (by unfold m;omega)
  let F:Nat→Nat→ChartCoef K
    | n,0=>f₀ n
    | n,1=>f₁ n
    | n,2=>f₂ n
    | n,_=>f₃ n
  let U:=fun n=>Fog m (C.x n) (C.w n) (C.speed n) (F n)
  have hits:A.p (fun n=>U (J.board n) (J.row n)):=by
    apply A.more (A.both (A.both y₀ y₁) (A.both y₂ y₃))
    intro n l k e
    rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl|rfl
    · exact l.1.1
    · exact l.1.2
    · exact l.2.1
    exact l.2.2
  apply Run.reject w (P:=U) hits
  intro B
  obtain ⟨N,_,j⟩:=seven law cg bar cp rp dp (no_carrier law cg bar cp R) B m
  refine ⟨N,?_⟩
  intro n a _ _ _
  obtain ⟨E,s,r,y,np⟩:=parent n
  have z:count (J.t n) (U n)≤count E (U n):=List.Sublist.length_le (s.filter _)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B z) (j a r y (C.speed n) np (F n))

end Fleet
end Harbor
end
end Aperture101.Motion
