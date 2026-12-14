import ApertureBoard101
/- A finite-rank generic drawing produces all finite carriers with a common density cost. -/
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

theorem harvest [LE K] (ch:Unramified K)
    {x y:Nat→V→K} {w:Nat→Quad V→K×K}
    (raw:∀n,Raw (J.s n) (J.t n) (x n) (y n) (w n) R)
    (r:readable J X) (b:Best J X (book J L) A)
    (len:∀i,(L i).length=d) (start:x∈L .A)
    (e:∀z∈wanted J L,Dep (Gen (fiber A J.board) ((feeding J L).map (Germ.mk A))) (Germ.mk A z)):
    ∃m D:Nat,Carrier V R d m D:=by
  have f:Free (fiber A J.board) ((feeding J L).map (Germ.mk A)):=by
    rw [feeding,List.map_append]
    exact b.both_free r (by intro h;cases h)
  obtain ⟨m,u⟩:=combined_root ch f e
  obtain ⟨P,v,t⟩:=u m (by omega)
  obtain ⟨Q,g,l⟩:=b.pays.cert
  let F:=fun n=>P n ∧ Q n
  have a:A.p F:=A.both v g
  obtain ⟨D,p⟩:=b.ok.frequently a
  refine ⟨m,D,?_⟩
  intro q r N
  have regularity:∀B:Ultra,J.Thick B→B.p F→budget B J.board id X (book J L):=by
    intro B _ h
    exact l B id (B.more h (fun _ k=>k.2))
  obtain ⟨M,h⟩:=regular ch b regularity len q r
  obtain ⟨n,i,o⟩:=p (N+M)
  refine ⟨J.s n,cards J F n,x n,y n,w n,atBoard L n,(raw n).restrict List.filter_sublist,
    Nat.le_trans (by omega) (Nat.le_of_lt (J.dec n)),o,?_,?_,h n (by omega),?_⟩
  · intro j;simp only [atBoard,List.length_map,len]
  · exact List.mem_map_of_mem start
  exact transfer (P:=F) (fun z w=>(t z w).smaller (fun _ a=>a.1)) n

end Harbor
end
end Aperture101.Motion
