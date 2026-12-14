import ApertureLocker101
/- A finite small-event interface; failure yields one common row model, with arbitrary varying coefficients. -/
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

variable [LE K]

def moving (D:Pen K) (x:V→K) (e:Quad V):Prop:=D (cross (fun i=>x (name i e)))≠0

abbrev Test (I V K:Type) [Field K]:=
  (V→K)→(V→K)→(Quad V→K×K)→Pen K→I→Quad V→Prop

def Thin (R:K) (B:Nat) (P:Test I V K):Prop:=
  ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
    N≤s.length→Raw s t x y w R→∀D:Pen K,∀z:I,
      B*count t (fun e=>moving D x e ∧ P x y w D z e)<s.length^2

structure Sample (P:Test I V K) (R:K) (B n:Nat) where
  s:List V
  t:List (Quad V)
  x:V→K
  y:V→K
  w:Quad V→K×K
  speed:Pen K
  z:I
  raw:Raw s t x y w R
  volume:n<s.length
  mass:s.length^2≤B*t.length
  seen:∀e∈t,moving speed x e ∧ P x y w speed z e

theorem collect {P:Test I V K} {B:Nat} (f:¬Thin R B P) (n:Nat):
    Nonempty (Sample P R B n):=by
  apply Classical.byContradiction
  intro h
  apply f
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro s t x y w g r D z
  apply Nat.lt_of_not_ge
  intro e
  let l:=Array101.Hol.select t (fun e=>moving D x e ∧ P x y w D z e)
  have sub:l.Sublist t:=List.filter_sublist
  exact h ⟨⟨s,l,x,y,w,D,z,r.restrict sub,g,e,fun _ v=>(Array101.Abel.selected.mp v).2⟩⟩

def layout {P:Test I V K} {B:Nat} (C:∀n,Sample P R B n):Deck V where
  s n:=(C n).s
  t n:=(C n).t
  dec n:=(C n).volume
  nd n:=(C n).raw.gr.nv
  marks n:=(C n).raw.gr.nd
  link n i j d:=⟨designate (C n).raw.gr i,designate (C n).raw.gr j,
    fun _ he _ hf=>role_unique (C n).raw.gr d he hf⟩
  size:=⟨B,fun n=>(C n).mass⟩

def running {P:Test I V K} {B:Nat} (C:∀n,Sample P R B n):Run (layout C) R where
  x n:=(C n).x
  y n:=(C n).y
  w n:=(C n).w
  speed n:=(C n).speed
  raw n:=(C n).raw
  curve n e h:=((C n).seen e h).1

def passing (C:Run J R) (A:Ultra) (P:Test I V K) (z:Nat→I):Prop:=
  A.p (fun u=>let n:=J.board u;P (C.x n) (C.y n) (C.w n) (C.speed n) (z n) (J.row u))

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem certify (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    {B:Nat} (m:Nat) (e:2≤m) {P:Test I V K}
    (block:∀(J:Deck V) (C:Run J R) (A:Ultra),C.Slice A m→∀z:Nat→I,passing C A P z→False):
    Thin R B P:=by
  apply Classical.byContradiction
  intro h
  let C:=fun n=>Classical.choice (collect h n)
  obtain ⟨A,t⟩:=(running C).sample law cg bar cp m e
  exact block _ _ A t (fun n=>(C n).z) (A.more t.thick.rows (fun _ p=>((C _).seen _ p).2))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tied {τ:Nat→Nat} {L:List (Nat→K)} {f:Nat→ChartCoef K} (ch:Unramified K)
    (h:fault A τ m L f):
    ¬Free (fiber A τ) (L.map (Germ.mk A)):=by
  intro g
  have r:=rank_transport (r:=(L.map (Germ.mk A)).reverse) (ground A τ) g (by simp)
    (fun i t=>Gen.has _ (by simpa using t))
  let p:ChartCoef (Cloud A K):=fun j=>Germ.mk A (fun n=>f (τ n) j)
  have a:script m p (L.map (Germ.mk A))=0:=by
    rw [script_natural m L (fun i=>f (τ i))]
    exact (agree_iff A _ (fun _=>0)).mpr (A.more h (fun _ t=>t.2))
  obtain ⟨j,u,e⟩:=A.some (ilist m L.length) (fun n j=>f (τ n) j≠0)
    (A.more h (fun _ d=>by simpa only [List.length_map,Census.Active] using d.1))
  have v:=script_untied (ch.cloud A) (ground _ _) r m p
    (fun i _=>⟨fun n=>f n i,rfl⟩) a j (by simpa only [List.length_map] using u)
  exact (diff_iff A (fun n=>f (τ n) j) (fun _=>0)).mpr e v

def Rooted (m:Nat) (f:ChartCoef K) (x:K) (l:List K):Prop:=
  script m f (x::l)=0 ∧ ∃j<m,script m (fun i=>f (j::i)) l≠0

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem root_dep {τ:Nat→Nat} {L:List (Nat→K)} {g:Nat→K} {f:Nat→ChartCoef K}
    (ch:Unramified K) (v:A.p (fun n=>Rooted m (f (τ n)) (g n) (L.map (fun x=>x n)))):
    Dep (Gen (fiber A τ) (L.map (Germ.mk A))) (Germ.mk A g):=by
  apply Classical.byContradiction
  intro h
  let p:ChartCoef (Cloud A K):=fun j=>Germ.mk A (fun n=>f (τ n) j)
  obtain ⟨j,u,e⟩:=A.some (List.range m)
    (fun n j=>script m (fun i=>f (τ n) (j::i)) (L.map (fun x=>x n))≠0)
    (A.more v (fun _ d=>by simpa only [List.mem_range] using d.2))
  have a:script m p ((Germ.mk A g)::L.map (Germ.mk A))=0:=by
    change script m p ((g::L).map (Germ.mk A))=0
    rw [script_natural m (g::L) (fun i=>f (τ i))]
    exact (agree_iff A _ (fun _=>0)).mpr (A.more v (fun _ t=>t.1))
  have q:= (ch.cloud A).stripe_only (f:=fun j=>script m (fun i=>p (j::i)) (L.map (Germ.mk A)))
    (fun j _=>script_valid (Gen.base _ _) (fun i _=>Gen.sub _ _ ⟨fun n=>f n (j::i),rfl⟩)
      (fun _ b=>Gen.has _ b)) (Gen.base _ _) h a j (List.mem_range.mp u)
  have z:=script_natural (A:=A) m L (fun n i=>f (τ n) (j::i))
  exact (diff_iff A _ (fun _=>0)).mpr e (z.symm.trans q)

end Pendulum

end
end Aperture101.Motion
