import ApertureCrew101
/- Obtain an attained basis retaining the actual x variable in every role. -/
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
  {X Y Z:Table K} {i j o:Role}
  {P Q:Nat→Prop} {l₀:List (Nat→K)} {u₀:Nat→ChartCoef K}
  {d h D:Nat} {L:Role→List (Nat→V→K)}

theorem skim {I:Type} (s:Base S) (p:I→K) (G:List I):
    ∃H:List I,H⊆G ∧ Free S (H.map p) ∧ ∀i∈G,Dep (Gen S (H.map p)) (p i):=by
  induction G generalizing S with
  | nil=>exact ⟨[],List.Subset.refl _,.nil,by simp⟩
  | cons x g ih=>
    by_cases z:Dep S (p x)
    · obtain ⟨h,l,f,u⟩:=ih s
      refine ⟨h,List.subset_cons_of_subset _ l,f,?_⟩
      intro i t
      rcases List.mem_cons.mp t with rfl|t
      · exact z.lift (Gen.sub _ _)
      exact u i t
    obtain ⟨h,l,f,u⟩:=ih (Gen.base S [p x])
    refine ⟨x::h,List.cons_subset_cons _ l,.cons z f,?_⟩
    intro i t
    rcases List.mem_cons.mp t with rfl|t
    · exact native (Gen.base _ _) (Gen.has _ (by simp))
    have q:=u _ t
    rw [double,List.singleton_append] at q
    exact q

def spot (J:Deck V) (A:Ultra) (i:Role) (f:Nat→V→K):Cloud A K:=
  Germ.mk A (fun n=>f (J.board n) (J.slot i n))

def viewed (J:Deck V) (A:Ultra) (L:Tracks V K) (i:Role):List (Cloud A K):=
  (book J L i).map (Germ.mk A)

omit [Field K] in
theorem viewed_map (J:Deck V) (A:Ultra) (L:Tracks V K) (i:Role):
    viewed J A L i=(L i).map (spot J A i):=by
  rw [viewed,book,List.map_map];rfl

omit [Field K] in
theorem viewed_length (J:Deck V) (A:Ultra) (L:Tracks V K) (i:Role):
    (viewed J A L i).length=(L i).length:=by rw [viewed_map,List.length_map]

theorem trim {x:Nat→V→K} {M:Tracks V K} (o:Role) (u:x∈M o)
    (h:¬Dep (fiber A J.board) (spot J A o x)):
    ∃l:List (Nat→V→K),x∈l ∧ l⊆M o ∧ Free (fiber A J.board) (l.map (spot J A o)) ∧
      ∀i∈M o,Dep (Gen (fiber A J.board) (l.map (spot J A o))) (spot J A o i):=by
  obtain ⟨g,t,f,p⟩:=skim (Gen.base (fiber A J.board) [spot J A o x]) (spot J A o) (M o)
  refine ⟨x::g,by simp,List.cons_subset.mpr ⟨u,t⟩,.cons h f,?_⟩
  intro i l
  have e:=p _ l
  rw [double,List.singleton_append] at e
  exact e

theorem start_clean {x:Nat→V→K} {M:Tracks V K} (a:Best J (book J M) Y A)
    (u:∀o,x∈M o) (h:∀o,¬Dep (fiber A J.board) (spot J A o x)):
    ∃L:Tracks V K,(∀o,x∈L o) ∧ (∀o,L o⊆M o) ∧ Best J (book J M) (book J L) A:=by
  let L:Tracks V K:=fun o=>(trim o (u o) (h o)).choose
  have H:=fun o=>(trim o (u o) (h o)).choose_spec
  have sub:∀o,book J L o⊆book J M o:=fun o=>List.map_subset _ (H o).2.1
  have cost:budget A J.board id (book J M) (book J L):=by
    intro o z m
    obtain ⟨j,t,rfl⟩:=List.mem_map.mp m
    have d:Dep (Gen (fiber A J.board) (viewed J A L o)) (spot J A o j):=by
      rw [viewed_map];exact (H o).2.2.2 _ t
    exact d
  have le (o:Role):(book J L o).length≤(Y o).length:=by
    have f:Free (fiber A J.board) (viewed J A L o):=by
      rw [viewed_map];exact (H o).2.2.1
    have g:(viewed J A L o).length≤((Y o).map (Germ.mk A)).length:=by
      apply Sundial.squeeze f (ground _ _)
      intro z m
      obtain ⟨j,t,rfl⟩:=List.mem_map.mp m
      exact a.pays o _ (sub o t)
    simpa only [viewed,List.length_map] using g
  refine ⟨L,fun o=>(H o).1,fun o=>(H o).2.1,⟨a.ok,sub,cost⟩,?_⟩
  intro Z B r
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le .A) (le .B)) (le .C))
    (le .D)) (a.best Z B r)
end Harbor
end
end Aperture101.Motion
