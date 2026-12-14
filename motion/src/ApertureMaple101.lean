import ApertureVale101
/- Take the strong parent along a dense sublist when sampling coefficient packets. -/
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
variable {b₀ u₀:Nat}

def Scant (R:K) (d B:Nat) (P:Pendulum.Test I V K):Prop:=
  ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
    N≤s.length→Raw s t x y w R→Strong s t d→∀D:Pen K,
    ¬Mast.display s x y (fun i=>D (x i)) (fun i=>D (y i))→∀z:I,
      B*count t (P x y w D z)<s.length^2

def denied (V:Type) (R:K):Prop:=∀d m D:Nat,¬Array101.Meadow.Carrier V R d m D

structure Witness (P:Test I V K) (R:K) (d B n:Nat) where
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
  E:List (Quad V)
  original:t.Sublist E ∧ Raw s E x y w R ∧ Strong s E d ∧
    ¬Mast.display s x y (fun p=>speed (x p)) (fun p=>speed (y p))
  seen:∀e∈t,P x y w speed z e

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem collect {P:Test I V K} {B:Nat} (f:¬Scant R d B P) (n:Nat):
    Nonempty (Witness P R d B n):=by
  apply Classical.byContradiction
  intro h
  apply f
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro s t x y w g r j D np z
  apply Nat.lt_of_not_ge
  intro e
  let l:=Array101.Hol.select t (P x y w D z)
  have sub:l.Sublist t:=List.filter_sublist
  exact h ⟨⟨s,l,x,y,w,D,z,r.restrict sub,g,e,t,⟨sub,r,j,np⟩,fun _ v=>(Array101.Abel.selected.mp v).2⟩⟩

def layout {P:Test I V K} {B:Nat} (C:∀n,Witness P R d B n):Deck V where
  s n:=(C n).s
  t n:=(C n).t
  dec n:=(C n).volume
  nd n:=(C n).raw.gr.nv
  marks n:=(C n).raw.gr.nd
  link n i j d:=⟨designate (C n).raw.gr i,designate (C n).raw.gr j,
    fun _ he _ hf=>role_unique (C n).raw.gr d he hf⟩
  size:=⟨B,fun n=>(C n).mass⟩

def running {P:Test I V K} {B:Nat} (C:∀n,Witness P R d B n):Fleet (layout C) R where
  x n:=(C n).x
  y n:=(C n).y
  w n:=(C n).w
  speed n:=(C n).speed
  raw n:=(C n).raw


def dark (m:Nat):Pendulum.Test (Nat→ChartCoef K) V K:=fun x _ w D f=>Fog m x w D f
def label (m:Nat):Pendulum.Test (Nat→ChartCoef K) V K:=fun x y w D f e=>
  Fog m x w D f e ∧ Pendulum.Chart m x y w D (f 0) e
def bundled (R:K) (m d N M:Nat):Pendulum.Test (Nat→ChartCoef K) V K:=fun x y w D f e=>
  Fog m x w D f e ∧ Packet R m d N M x y w D (f 0) e

theorem packet_bar (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (dp:0<d) (no:denied V R) (r:Nat):
    ∃N:Nat,∀M m B:Nat,Scant (V:=V) R d B (bundled R m r N M):=by
  obtain ⟨N,p⟩:=cease law cg bar cp rp r
  refine ⟨N,?_⟩
  intro M m B
  apply Classical.byContradiction
  intro h
  let C:=fun n=>Classical.choice (collect h n)
  obtain ⟨a,b,c,v⟩:=p M m d (running C) (fun n=>(C n).z) dp
    (fun n=>⟨(C n).E,(C n).original⟩) (fun n _ e=>((C n).seen _ e).1)
    (fun n _ e=>((C n).seen _ e).2)
  exact no a b c v

end Fleet
end Harbor
end
end Aperture101.Motion
