import AperturePorch101
/- Minimum address-cost branches have simultaneous pairwise-independent role jets. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

variable {τ σ:Nat→Nat} {L M:List (Nat→K)} {g h:Nat→K} {z₀:Cloud A K}

variable {X Y:Table K} {J:Deck V} {i j:Role}

def readable (J:Deck V) (X:Table K):Prop:=
  ∀i:Role,∀g∈X i,∃v:Nat→V→K,∀n,g n=v (J.board n) (J.slot i n)

structure Signed (J:Deck V) (X Y:Table K) (A:Ultra):Prop where
  ok:J.Thick A
  sub:∀i:Role,Y i⊆X i
  pays:budget A J.board id X Y

structure Best (J:Deck V) (X Y:Table K) (A:Ultra):Prop extends Signed J X Y A where
  best:∀Z:Table K,∀B:Ultra,Signed J X Z B→bill Y≤bill Z

theorem attain (J:Deck V) (X:Table K):∃A Y,Best J X Y A:=by
  obtain ⟨B,d⟩:=Deck.Thick.initial J
  have init:Signed J X X B:=⟨d,fun _=>List.Subset.refl _,fun _ _ m=>
    native (Gen.base _ _) (Gen.has _ (List.mem_map_of_mem m))⟩
  let P (m:Nat):Prop:=∃A Y,Signed J X Y A ∧ bill Y=m
  obtain ⟨_,⟨A,Y,s,rfl⟩,low⟩:=least_cost (P:=P) (n:=bill X) ⟨B,X,init,rfl⟩
  exact ⟨A,Y,s,fun Z W q=>low _ ⟨W,Z,q,rfl⟩⟩

theorem Best.deny (w:Best J X Y A) (d:J.Thick B) (pay:budget B J.board id X Y)
    (s:L⊆Y i) (l:L.length<(Y i).length) (f:deal B J.board id (Y i) L):False:=by
  let Z:=fun j=>if j=i then L else Y j
  have r:Signed J X Z B:=by
    refine ⟨d,?_,?_⟩
    · intro j
      unfold Z
      split
      · subst j;exact s.trans (w.sub i)
      exact w.sub _
    intro j
    unfold Z
    split
    · subst j;exact (pay i).trans f
    exact pay _
  exact Nat.not_lt_of_le (w.best Z B r) (trim_bill l)

theorem Best.single (w:Best J X Y A) (i:Role):
    Free (fiber A J.board) ((Y i).map (pull A id)):=by
  apply Classical.byContradiction;intro no
  obtain ⟨l,s,e,b⟩:=shrink (ground _ _) no
  exact w.deny w.ok w.pays s e b

theorem home_frozen (r:readable J X) (s:M⊆X i) (l:L⊆X j) {p:Nat→V}
    (h:B.p (fun n=>P (σ n) ∧ J.board n=J.board (σ n) ∧
      J.slot j n=J.slot j (σ n) ∧ J.slot i (σ n)=p (J.board (σ n)))):
    Below (home B J.board σ (M++L)) (home B J.board id L) :=by
  refine Gen.into (Gen.base _ _) ?_ ?_
  · rintro _ ⟨f,rfl⟩
    apply Gen.sub _ _
    exact ⟨f,(agree_iff _ _ _).mpr (B.more h (fun n u=>congrArg f u.2.1))⟩
  intro x a
  obtain ⟨g,m,rfl⟩:=List.mem_map.mp a
  rcases List.mem_append.mp m with o|o
  · obtain ⟨f,t⟩:=r _ _ (s o)
    apply Gen.sub _ _
    refine ⟨fun n=>f n (p n),(agree_iff _ _ _).mpr (B.more h ?_)⟩
    intro n q
    change f (J.board n) (p (J.board n))=g (σ n)
    rw [t,q.2.1,q.2.2.2]
  obtain ⟨f,t⟩:=r _ _ (l o)
  have e:pull B σ g=pull B id g:=by
    apply (agree_iff _ _ _).mpr;apply B.more h
    intro n q
    change g (σ n)=g n
    rw [t,t n,q.2.1,q.2.2.1]
  rw [e]
  exact Gen.has _ (List.mem_map_of_mem o)

theorem Best.both_free (r:readable J X) (w:Best J X Y A) (d:i≠j):
    Free (fiber A J.board) ((Y i).map (pull A id) ++ (Y j).map (pull A id)):=by
  refine freeOver (w.single i) (Gen.base _ _) (Gen.sub _ _) (fun _ m=>Gen.has _ m) ?_
  apply Classical.byContradiction;intro no
  obtain ⟨l,s,e,u⟩:=shrink (Gen.base _ _) no
  have a:deal A J.board id (Y j) (Y i++l):=by
    intro x m
    unfold home;rw [List.map_append,←double]
    exact u x m
  obtain ⟨P,b,t⟩:=w.pays.cert
  obtain ⟨Q,c,k⟩:=a.cert
  obtain ⟨B,σ,p,ok,v,m⟩:=w.ok.rebase (A.both b c) d
  have h:=home_frozen (σ:=σ) (P:=fun n=>P n∧Q n) (B:=B) (p:=p) r (w.sub i) (s.trans (w.sub j)) m
  have transfer:=k B σ (B.more m (fun _ x=>x.1.2))
  apply w.deny ok (t B id (B.more v (fun _ x=>x.1))) s e
  intro x mx
  have z:= (transfer x mx).lift h
  obtain ⟨f,t⟩:=r _ _ (w.sub j mx)
  have eq:pull B σ x=pull B id x:=by
    apply (agree_iff _ _ _).mpr;apply B.more m
    intro n q
    change x (σ n)=x n
    rw [t,t n,q.2.1,q.2.2.1]
  exact eq▸z

end Census

end
end Aperture101.Motion
