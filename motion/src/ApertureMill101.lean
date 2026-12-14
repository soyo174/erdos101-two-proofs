import ApertureOil101
import SwiftTarget101
/- Simultaneous pairwise genericity of six-component jets over the full moving field of a sequence of dense charts. -/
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

open Array101.Swift (Mark Separate data)
variable {U:Deck V} {H:Nat→V→Mark K}

def labels (U:Deck V) (H:Nat→V→Mark K) (o:Role) (n:Nat):Mark K:=
  H (U.board n) (U.slot o n)

def record (U:Deck V) (H:Nat→V→Mark K) (o:Role):List (Nat→K):=
  [fun n=>(labels U H o n).x,fun n=>(labels U H o n).y,
   fun n=>(labels U H o n).u,fun n=>(labels U H o n).v,
   fun n=>(labels U H o n).l,fun n=>(labels U H o n).m]

def zoom (A:Ultra) (U:Deck V) (H:Nat→V→Mark K) (o:Role):Mark (Cloud A K):=
  ⟨mk A (fun n=>(labels U H o n).x),mk A (fun n=>(labels U H o n).y),
   mk A (fun n=>(labels U H o n).u),mk A (fun n=>(labels U H o n).v),
   mk A (fun n=>(labels U H o n).l),mk A (fun n=>(labels U H o n).m)⟩

omit [Field K] in
theorem readable_marks (U:Deck V) (H:Nat→V→Mark K):readable U (record U H):=by
  intro o g h
  simp [record] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun n v=>(H n v).x,fun _=>rfl⟩
  · exact ⟨fun n v=>(H n v).y,fun _=>rfl⟩
  · exact ⟨fun n v=>(H n v).u,fun _=>rfl⟩
  · exact ⟨fun n v=>(H n v).v,fun _=>rfl⟩
  · exact ⟨fun n v=>(H n v).l,fun _=>rfl⟩
  exact ⟨fun n v=>(H n v).m,fun _=>rfl⟩

theorem twins (U:Deck V) (H:Nat→V→Mark K):
    ∃A:Ultra,U.Thick A∧∀i j:Role,i≠j→Separate (fiber A U.board) (zoom A U H i) (zoom A U H j):=by
  obtain ⟨A,Y,w⟩:=attain U (record U H)
  let l (i:Role):=(Y i).map (pull A id)
  have e (i:Role):data (zoom A U H i)=(record U H i).map (pull A id):=rfl
  have sub (i:Role):l i⊆data (zoom A U H i):=by
    rw [e]
    intro x u
    obtain ⟨g,h,rfl⟩:=List.mem_map.mp u
    exact List.mem_map_of_mem (w.sub i h)
  have coeff (i:Role):∀x∈data (zoom A U H i),Dep (Gen (fiber A U.board) (l i)) x:=by
    rw [e]
    intro x u
    obtain ⟨g,h,rfl⟩:=List.mem_map.mp u
    exact w.pays i g h
  exact ⟨A,w.ok,fun i j q=>⟨l i,l j,sub i,sub j,w.both_free (readable_marks U H) q,
    coeff i,coeff j⟩⟩

end Census

end
end Aperture101.Motion
