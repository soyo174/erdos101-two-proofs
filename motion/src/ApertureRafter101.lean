import ApertureThistle101
/- Honest moving-board data, dense pullback, and nondegenerate position pairs. -/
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

open Array101.Swift (Mark Separate High Target)
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Wave (Strong)
open Glint
variable {o:Role} {J D:Nat} {R:K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

structure Stage (V K:Type) [Field K] [LE K] (R:K) (J D m:Nat) (o:Role) (n:Nat) where
  s:List V
  t:List (Quad V)
  core:List (Quad V)
  x:V→K
  y:V→K
  w:Quad V→K×K
  d:Diff (All K)
  p:V
  c:K
  f:ChartCoef K
  g:ChartCoef K
  raw:Raw s t x y w R
  strong:Strong s t J
  sub:core.Sublist t
  large:n<s.length
  mass:s.length^2≤D*core.length
  live:Route t x (fun i=>d.fn (x i)) p p c
  ne:c≠0
  act₁:Active m 3 f
  act₂:Active m 3 g
  cut:∀e∈core,oneCut d m o x y f g e

variable {C:∀n,Stage V K R J D m o n}

def bed (C:∀n,Stage V K R J D m o n):Deck V where
  s n:=(C n).s
  t n:=(C n).core
  dec n:=(C n).large
  nd n:=(C n).raw.gr.nv
  marks n:=(C n).raw.gr.nd.sublist (C n).sub
  link n i j d:=by
    let g:=((C n).raw.restrict (C n).sub).gr
    exact ⟨designate g i,designate g j,fun _ he _ hf=>role_unique g d he hf⟩
  size:=⟨D,fun n=>(C n).mass⟩

def frames (C:∀n,Stage V K R J D m o n) (n:Nat) (v:V):Mark K:=
  let x:=(C n).x v
  let y:=(C n).y v
  let f:=(C n).d.fn
  ⟨x,y,f x,f y,f (f x),f (f y)⟩

abbrev pts (A:Ultra) (C:∀n,Stage V K R J D m o n):Role→Mark (Cloud A K):=
  zoom A (bed C) (frames C)

abbrev basis (A:Ultra) (C:∀n,Stage V K R J D m o n):Cloud A K→Prop:=
  fiber A (bed C).board

abbrev xx (C:∀n,Stage V K R J D m o n) (i:Role) (u:Nat):K:=
  (C ((bed C).board u)).x ((bed C).slot i u)

abbrev yy (C:∀n,Stage V K R J D m o n) (i:Role) (u:Nat):K:=
  (C ((bed C).board u)).y ((bed C).slot i u)

abbrev uu (C:∀n,Stage V K R J D m o n) (i:Role) (u:Nat):K:=
  (C ((bed C).board u)).d.fn (xx C i u)

abbrev vv (C:∀n,Stage V K R J D m o n) (i:Role) (u:Nat):K:=
  (C ((bed C).board u)).d.fn (yy C i u)

abbrev often (A:Ultra) (C:∀n,Stage V K R J D m o n) (P:Nat→Quad V→Prop):Prop:=
  A.p (fun u=>P ((bed C).board u) ((bed C).row u))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rich (w:(bed C).Thick A) {P:Nat→Quad V→Prop} (h:often A C P):
    ∃B:Nat,0<B ∧ ∀N,∃n,N≤n ∧ (C n).s.length^2≤B*count (C n).t (P n):=by
  obtain ⟨B,l⟩:=w.frequently h
  refine ⟨B+1,Nat.succ_pos _,?_⟩
  intro N
  obtain ⟨n,a,b⟩:=l N
  refine ⟨n,a,Nat.le_trans b (Nat.mul_le_mul (Nat.le_succ _) ?_)⟩
  refine Nat.le_trans (count_mono _ (q:=P n) ?_) (show
    count (C n).core (P n)≤count (C n).t (P n) from ((C n).sub.filter _).length_le)
  intro e he m
  simpa only [Deck.board,Deck.row,(bed C).recover n e he] using m

theorem active_curve {f:ChartCoef K} (p:Active n 2 f):
    liveCurve (fun x y=>script n f [x,y]):=by
  obtain ⟨k,h,q⟩:=p
  obtain ⟨i,a,l,b,rfl⟩:=in_ilist.mp h
  obtain ⟨j,c,d,t,rfl⟩:=in_ilist.mp b
  rw [List.mem_singleton.mp t] at q
  obtain ⟨y,u⟩:=nonzero_stripe (c₀:=fun d=>f [i,d]) c q
  obtain ⟨x,v⟩:=nonzero_stripe (c₀:=fun i=>stripe n (fun d=>f [i,d]) y) a u
  exact ⟨x,y,v⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cannot (w:(bed C).Thick A) {P:Nat→Quad V→Prop} (h:often A C P)
    (f:∀B:Nat,0<B→∃N:Nat,∀n,N≤(C n).s.length→∀e∈(C n).t,P n e→
      B*count (C n).t (P n)<(C n).s.length^2):False:=by
  obtain ⟨B,l,u⟩:=rich w h
  obtain ⟨N,t⟩:=f B l
  obtain ⟨n,a,b⟩:=u N
  have v:0<(C n).s.length^2:=Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (C n).large)
  have z:0<count (C n).t (P n):=Nat.pos_of_ne_zero (by
    intro r;rw [r,Nat.mul_zero] at b;omega)
  obtain ⟨e,m⟩:=List.exists_mem_of_length_pos
    (show 0<(Array101.Hol.select (C n).t (P n)).length from z)
  have p:=Array101.Abel.selected.mp m
  exact Nat.not_lt_of_le b (t n (Nat.le_trans a (Nat.le_of_lt (C n).large)) e p.1 p.2)

theorem position (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (w:(bed C).Thick A) (i:Role):
    Free (basis A C) [(pts A C i).x,(pts A C i).y]:=by
  by_cases g:Untied (basis A C) [mk A (xx C i),mk A (yy C i)]
  · have f:Free (basis A C) [mk A (yy C i),mk A (xx C i)]:=Untied.free (ground _ _) g
    exact rank_transport (r:=[mk A (xx C i),mk A (yy C i)]) (ground _ _) f (by simp)
      (fun a h=>Gen.has _ (by simp at *;grind))
  obtain ⟨m,f,h⟩:=expose (A:=A) (L:=[xx C i,yy C i]) (τ:=(bed C).board) g
  let P (n:Nat) (e:Quad V):=Valid m (f n) [(C n).x (name i e),(C n).y (name i e)]
  apply (cannot (P:=P) w h ?_).elim
  intro B _
  obtain ⟨N,_,z⟩:=sparse_curve law cg bar cp R B (m+m) i
  refine ⟨N,?_⟩
  intro n a e _ q
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ t=>t.2)))
    (z (C n).raw a _ (screen m (f n)) (active_curve q.1))

end Census

end
end Aperture101.Motion
