import ApertureBrass101
/- Generic simultaneous finite-order jets on raw moving-cross-ratio boards. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A:Ultra} {J:Deck V} {R:K}

structure Run (J:Deck V) (R:K) [LE K] where
  x:Nat→V→K
  y:Nat→V→K
  w:Nat→Quad V→K×K
  speed:Nat→Pen K
  raw:∀n,Raw (J.s n) (J.t n) (x n) (y n) (w n) R
  curve:∀n,∀e∈J.t n,speed n (cross (fun i=>x n (name i e)))≠0

namespace Run
variable [LE K] (C:Run J R)

def values (f:Nat→V→K) (i:Role):Nat→K:=fun n=>f (J.board n) (J.slot i n)
def paths (f:Nat→V→K) (r:Nat) (i:Role):Nat→K:=
  values (J:=J) (fun n v=>power (C.speed n) (f n v) r) i
def table (m:Nat):Table K:=fun i=>
  ((List.range (m+1)).map (fun r=>C.paths C.x r i)) ++
  ((List.range (m+1)).map (fun r=>C.paths C.y r i))

theorem read (m:Nat):readable J (C.table m):=by
  intro i g h
  rcases List.mem_append.mp h with u|v
  · obtain ⟨r,_,rfl⟩:=List.mem_map.mp u
    exact ⟨fun n v=>power (C.speed n) (C.x n v) r,fun n=>rfl⟩
  obtain ⟨r,_,rfl⟩:=List.mem_map.mp v
  exact ⟨fun n v=>power (C.speed n) (C.y n v) r,fun n=>rfl⟩

def x₀ (A:Ultra) (i:Role):Cloud A K:=Germ.mk A (values (J:=J) C.x i)
def y₀ (A:Ultra) (i:Role):Cloud A K:=Germ.mk A (values (J:=J) C.y i)
def line (A:Ultra):Cloud A K:=Germ.mk A (fun n=>(C.w (J.board n) (J.row n)).1)
def intercept (A:Ultra):Cloud A K:=Germ.mk A (fun n=>(C.w (J.board n) (J.row n)).2)
def clock (A:Ultra):Diff (All (Cloud A K)):=
  dial A J.board (fun n=>⟨(C.speed n).fn,fun _=>trivial,
    fun _ _=>(C.speed n).sub _ _,fun _ _=>(C.speed n).mul _ _⟩)
def rate (A:Ultra):Pen (Cloud A K):=
  ⟨(C.clock A).fn,fun _ _=>(C.clock A).sub trivial trivial,
    fun _ _=>(C.clock A).mul trivial trivial⟩

def card (A:Ultra) (i:Role):Mark (Cloud A K):=
  let x:=C.x₀ A i
  let y:=C.y₀ A i
  let D:=C.rate A
  ⟨x,y,D x,D y,D (D x),D (D y)⟩

theorem lift (A:Ultra) (f:Nat→V→K) (i:Role) (r:Nat):
    Germ.mk A (C.paths f r i)=power (C.rate A) (Germ.mk A (values (J:=J) f i)) r:=by
  induction r generalizing f with
  | zero=>rfl
  | succ n h=>exact h (fun u v=>C.speed u (f u v))

theorem testX (A:Ultra) (i:Role) (e:k≤m):
    power (C.rate A) (C.x₀ A i) k∈(C.table m i).map (Germ.mk A):=by
  rw [x₀,← C.lift]
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_range.mpr (Nat.lt_succ_of_le e))))

theorem testY (A:Ultra) (i:Role) (e:k≤m):
    power (C.rate A) (C.y₀ A i) k∈(C.table m i).map (Germ.mk A):=by
  rw [y₀,← C.lift]
  exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_range.mpr (Nat.lt_succ_of_le e))))

theorem consistent (A:Ultra) (i:Role) (e:2≤m):
    data (C.card A i)⊆(C.table m i).map (Germ.mk A):=by
  intro z v
  simp only [data,card,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl
  · exact C.testX A i (k:=0) (m:=m) (by omega)
  · exact C.testY A i (k:=0) (m:=m) (by omega)
  · exact C.testX A i (k:=1) (m:=m) (by omega)
  · exact C.testY A i (k:=1) (m:=m) (by omega)
  · exact C.testX A i (k:=2) (m:=m) e
  exact C.testY A i (k:=2) (m:=m) e

theorem covers (A:Ultra) (i:Role) (m:Nat):
    steps (C.rate A) (C.x₀ A i) (C.y₀ A i) (m+1)⊆(C.table m i).map (Germ.mk A):=by
  intro z h
  rcases List.mem_append.mp h with p|q
  · obtain ⟨r,s,rfl⟩:=List.mem_map.mp p
    exact C.testX A i (Nat.le_of_lt_succ (List.mem_range.mp s))
  obtain ⟨r,s,rfl⟩:=List.mem_map.mp q
  exact C.testY A i (Nat.le_of_lt_succ (List.mem_range.mp s))

theorem choose_row (ch:Unramified K) (m:Nat) (m₀:2≤m):
    ∃A:Ultra,J.Thick A ∧
      Relay (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) m ∧
      (∀i j:Role,i≠j→Separate (fiber A J.board) (C.card A i) (C.card A j)) ∧
      (∀i j:Role,i≠j→Whistle (fiber A J.board)
        (steps (C.rate A) (C.x₀ A i) (C.y₀ A i) (m+1))
        (steps (C.rate A) (C.x₀ A j) (C.y₀ A j) (m+1))):=by
  obtain ⟨A,w,t⟩:=signals ch J (C.read m)
  refine ⟨A,w,?_,?_,?_⟩
  · intro i j d P h
    obtain ⟨Q,v,c,z⟩:=t i j d P h
    exact ⟨Q,v,fun k e=>⟨c _ (C.testX _ _ e),c _ (C.testY _ _ e),
      z _ (C.testX _ _ e),z _ (C.testY _ _ e)⟩⟩
  · intro i j d
    apply separate (ch.cloud A) (ground _ _)
    intro P h
    obtain ⟨Q,v,c,z⟩:=t j i (Ne.symm d) P h
    exact ⟨Q,v,fun _ u=>c _ (C.consistent _ _ m₀ u),fun _ u=>z _ (C.consistent _ _ m₀ u)⟩
  intro i j d P h
  obtain ⟨Q,v,c,z⟩:=t i j d P h
  exact ⟨Q,v,fun _ u=>c _ (C.covers _ _ m u),fun _ u=>z _ (C.covers _ _ m u)⟩

theorem rise_line (w:J.Thick A) (i:Role):
    C.y₀ A i=C.line A*C.x₀ A i+C.intercept A:=by
  refine (agree_iff A (values (J:=J) C.y i)
    (fun n=>(C.w (J.board n) (J.row n)).1*values (J:=J) C.x i n+
      (C.w (J.board n) (J.row n)).2)).mpr (A.more w.rows ?_)
  intro n e
  exact (C.raw _).sh _ e _ (chosen i _)

theorem changing (w:J.Thick A):C.rate A (cross (C.x₀ A))≠0:=
  (diff_iff A (fun n=>C.speed (J.board n) (cross (fun i=>C.x (J.board n) (name i (J.row n)))))
    (fun _=>0)).mpr (A.more w.rows (fun _ r=>C.curve _ _ r))

theorem fixed_base (A:Ultra):(C.rate A).stable (fiber A J.board):=by
  intro x h
  exact stable (fun n=>⟨(C.speed n).fn,fun _=>trivial,
    fun _ _=>(C.speed n).sub _ _,fun _ _=>(C.speed n).mul _ _⟩) x h

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem apart (w:J.Thick A) (i j:Role) (d:i≠j):C.x₀ A i≠C.x₀ A j:=by
  refine (diff_iff A (values (J:=J) C.x i) (values (J:=J) C.x j)).mpr (A.more w.rows ?_)
  intro n e
  have h:=gap_apart (C.raw _).gp e d
  unfold values Deck.slot
  grind
end Run
end Pendulum

end
end Aperture101.Motion
