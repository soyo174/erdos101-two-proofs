import ApertureBoat101
/- Any pair determining the four finite blocks forces a common dimension and a Meadow carrier. -/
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

open Array101.Meadow (Carrier)

def joint (J:Deck V) (A:Ultra) (M:Tracks V K):Prop:=
  ∀i j:Role,i≠j→∀o,∀x∈viewed J A M o,
    Dep (Gen (fiber A J.board) (viewed J A M i++viewed J A M j)) x

omit [Field K] in
theorem book_read (J:Deck V) (M:Tracks V K):readable J (book J M):=by
  intro i g h
  obtain ⟨f,_,rfl⟩:=List.mem_map.mp h
  exact ⟨f,fun _=>rfl⟩

theorem joint.trim {M:Tracks V K} (z:joint J A M) (a:Best J (book J M) (book J L) A):joint J A L:=by
  intro i j d o x m
  have u:x∈viewed J A M o:=List.map_subset _ (a.sub o) m
  apply reduce _ (z i j d o x u)
  intro v h
  rcases List.mem_append.mp h with t|t
  · obtain ⟨f,k,rfl⟩:=List.mem_map.mp t
    exact (a.pays i f k).lift (Gen.down (.self _) (List.subset_append_left _ _))
  obtain ⟨f,k,rfl⟩:=List.mem_map.mp t
  exact (a.pays j f k).lift (Gen.down (.self _) (List.subset_append_right _ _))

theorem joint.price (z:joint J A L) (a:Best J X (book J L) A) (r:readable J X)
    (i j:Role):(L i).length≤(L j).length:=by
  obtain ⟨k,u,v,_⟩:=Sundial.fourth i j i
  have q:Free (fiber A J.board) (viewed J A L i++viewed J A L k):=a.both_free r u
  have e:(viewed J A L i++viewed J A L k).length≤(viewed J A L j++viewed J A L k).length:=by
    apply Sundial.squeeze q (ground _ _)
    intro x h
    rcases List.mem_append.mp h with p|p
    · exact z j k v i x p
    exact z j k v k x p
  simp only [List.length_append,viewed_length] at e;omega

theorem carrier_of_joint [LE K] (ch:Unramified K)
    {x y:Nat→V→K} {w:Nat→Quad V→K×K} {M:Tracks V K}
    (raw:∀n,Raw (J.s n) (J.t n) (x n) (y n) (w n) R)
    (a:Best J (book J M) Y A) (u:∀o,x∈M o) (h:∀o,¬Dep (fiber A J.board) (spot J A o x))
    (z:joint J A M):∃d m D:Nat,Carrier V R d m D:=by
  obtain ⟨L,t,_,b⟩:=start_clean a u h
  have e:=z.trim b
  have r:=book_read J M
  refine ⟨(L .A).length,harvest ch raw r b (fun i=>Nat.le_antisymm (e.price b r _ _) (e.price b r _ _))
    (t .A) ?_⟩
  intro v h
  rw [feeding,List.map_append]
  rcases List.mem_append.mp h with p|p
  · exact e .A .B (by intro x;cases x) .C _ (List.mem_map_of_mem p)
  exact e .A .B (by intro x;cases x) .D _ (List.mem_map_of_mem p)

end Harbor
end
end Aperture101.Motion
