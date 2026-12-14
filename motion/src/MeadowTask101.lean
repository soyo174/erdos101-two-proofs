import ApertureHamTask101
namespace Array101.Meadow
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}

def read (u:List (V→K)) (v:V) := u.map (· v)
def seed (l:Role→List (V→K)) (e:Quad V) :=
  read (l .A) (name .A e) ++ read (l .B) (name .B e)

def simple (n:Nat) (a:Nat→K) (z:K):Prop :=
  stripe (n+2) a z=0 ∧ a (n+1)≠0 ∧
  stripe (n+1) (fun j=>((j+1:Nat):K)*a (j+1)) z≠0

def ruled (l:Role→List (V→K)) (t:List (Quad V)) (m:Nat):Prop:=
  ∀i:Role,i=.C ∨ i=.D→∀g∈l i, ∃n:Nat,n<m ∧ ∃F:Nat→ChartCoef K,
    ∀e∈t,simple n (fun j=>script m (F j) (seed l e)) (g (name i e))

def rare (l:Role→List (V→K)) (t:List (Quad V)) (N d Q r:Nat):Prop :=
  ∀i:Role,∀f:ChartCoef K,(∃j∈ilist r d,f j≠0)→
    Q*count t (fun e=>script r f (read (l i) (name i e))=0)≤N^2

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Carrier (V:Type) (R:K) (d m D:Nat):Prop:=
  ∀Q r N:Nat, ∃s:List V, ∃t:List (Quad V),∃x y w,∃l:Role→List (V→K),
    Raw s t x y w R ∧ N≤s.length ∧ s.length^2≤D*t.length ∧ (∀i,(l i).length=d) ∧
      x∈l .A ∧ rare l t s.length d Q r ∧ ruled l t m

end
end Array101.Meadow