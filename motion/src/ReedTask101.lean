import ReedCross101
namespace Array101.Reed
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


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

open Array101.Sail (pick)

def bounded (T:List (Quad V)) (w:Quad V→K×K) (R:K):=
  ∀e∈T,Box R (w e).1 ∧ Box R (w e).2

def compatible (T:List (Quad V)) (x U V₀:V→K) (w S:Quad V→K×K):Prop:=
  ∀e∈T,∀i:Role, V₀ (name i e)-(w e).1*U (name i e)=(S e).1*x (name i e)+(S e).2

def above (m:Nat) (ε:K) (f:ChartCoef K) (w S:Quad V→K×K) (e:Quad V):=
  ∃i∈ilist m 3, ε≤rad (script m (fun l=>f (i++l)) [(S e).1,(S e).2,(w e).1,(w e).2])

def tuple (k:Nat) (x:V→K) (w S:Quad V→K×K) (e:Quad V):List K:=
  [x (pick k .C e),x (pick k .B e),x (pick k .A e),(S e).1,(S e).2,(w e).1,(w e).2]

def Task (V:Type) (R:K) (D k m:Nat):Prop:=
  ∀ε:K,0<ε→∃N:Nat,0<N ∧
    ∀{s:List V} {T:List (Quad V)} {x y U V₀:V→K} {w S:Quad V→K×K},
    Raw s T x y w R→N≤s.length→bounded T w R→bounded T S R→
    (∀p∈s,Box R (U p))→compatible T x U V₀ w S→∀f:ChartCoef K,
    (∀i∈ilist m 7,Box 1 (f i))→(∀e∈T,script m f (tuple k x w S e)=0)→
    D*count T (above m ε f w S)<s.length^2

end
end Array101.Reed
#print axioms Array101.Reed.Task