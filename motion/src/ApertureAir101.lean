import ApertureHelm101
/- Moving charts with arbitrary active-core rows; record finite vertical jets on the chosen minimum-cost core. -/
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

structure Fleet (J:Deck V) (R:K) [LE K] where
  x:Nat→V→K
  y:Nat→V→K
  w:Nat→Quad V→K×K
  speed:Nat→Pen K
  raw:∀n,Raw (J.s n) (J.t n) (x n) (y n) (w n) R
namespace Fleet
variable [LE K] (C:Fleet J R)

def logbook (m:Nat):Tracks V K:=fun _=>
  (List.range (m+1)).map (fun k n p=>power (C.speed n) (C.x n p) k)++
  (List.range (m+1)).map (fun k n p=>power (C.speed n) (C.y n p) k)

theorem home_x (m:Nat) (i:Role):C.x∈C.logbook m i:=by
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (Nat.zero_lt_succ m)))

def values (f:Nat→V→K) (i:Role):Nat→K:=fun n=>f (J.board n) (J.slot i n)
def paths (f:Nat→V→K) (r:Nat) (i:Role):Nat→K:=
  values (J:=J) (fun n v=>power (C.speed n) (f n v) r) i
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

theorem lift (A:Ultra) (f:Nat→V→K) (i:Role) (r:Nat):
    Germ.mk A (C.paths f r i)=power (C.rate A) (Germ.mk A (values (J:=J) f i)) r:=by
  induction r generalizing f with
  | zero=>rfl
  | succ n h=>exact h (fun u v=>C.speed u (f u v))


theorem profile (A:Ultra) (m:Nat) (i:Role):
    viewed J A (C.logbook m) i=steps (C.rate A) (C.x₀ A i) (C.y₀ A i) (m+1):=by
  rw [viewed_map,logbook,List.map_append,List.map_map,List.map_map,steps]
  congr 1
  · apply List.map_congr_left
    intro k _;exact C.lift A C.x i k
  apply List.map_congr_left
  intro k _;exact C.lift A C.y i k

theorem whistle (ch:Unramified K) (b:Best J (book J (C.logbook m)) F A) (i j:Role) (d:i≠j):
    Whistle (fiber A J.board)
      (steps (C.rate A) (C.x₀ A i) (C.y₀ A i) (m+1))
      (steps (C.rate A) (C.x₀ A j) (C.y₀ A j) (m+1)):=by
  rw [← C.profile,← C.profile]
  apply relay_of_free (ch.cloud A) (ground _ _) (b.both_free (book_read _ _) (Ne.symm d))
  · intro x u
    obtain ⟨f,t,rfl⟩:=List.mem_map.mp u
    exact b.pays i f t
  intro x u
  obtain ⟨f,t,rfl⟩:=List.mem_map.mp u
  exact b.pays j f t

theorem relay (ch:Unramified K) (b:Best J (book J (C.logbook m)) F A):
    Relay (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) m:=by
  intro i j d P quiet
  obtain ⟨Q,t,u,v⟩:=C.whistle ch b i j d P quiet
  exact ⟨Q,t,fun k e=>⟨u _ (inX _ _ _ (Nat.lt_succ_of_le e)),u _ (inY _ _ _ (Nat.lt_succ_of_le e)),
    v _ (inX _ _ _ (Nat.lt_succ_of_le e)),v _ (inY _ _ _ (Nat.lt_succ_of_le e))⟩⟩

theorem rise_line (w:J.Thick A) (i:Role):
    C.y₀ A i=C.line A*C.x₀ A i+C.intercept A:=by
  refine (agree_iff A (values (J:=J) C.y i)
    (fun n=>(C.w (J.board n) (J.row n)).1*values (J:=J) C.x i n+
      (C.w (J.board n) (J.row n)).2)).mpr (A.more w.rows ?_)
  intro n e
  exact (C.raw _).sh _ e _ (chosen i _)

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


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem recover (b:Best J (book J (C.logbook m)) F A)
    (c:Calm (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) m (C.line A) (C.intercept A))
    (q:Ceiling (C.rate A) (fiber A J.board) (C.x₀ A) (C.y₀ A) k)
    (km:k≤m) (ch:Unramified K):∃d n D:Nat,Array101.Meadow.Carrier V R d n D:=by
  apply carrier_of_joint ch C.raw b (C.home_x m)
  · intro i
    have p:=c.pos i
    cases p with
    | cons u _=>exact u
  intro i j d o
  rw [C.profile,C.profile,C.profile]
  exact stopped_joint c q km i j d o

end Fleet
end Harbor
end
end Aperture101.Motion
