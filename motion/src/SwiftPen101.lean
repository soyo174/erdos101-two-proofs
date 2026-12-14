import SwiftTarget101
namespace Array101.Swift
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

/-- Ordinary auxiliary variations, not assumed to commute with the time derivation. -/
structure Pen (K:Type) [Field K] where
  fn : K→K
  sub : ∀x y,fn (x-y)=fn x-fn y
  mul : ∀x y,fn (x*y)=fn x*y+x*fn y

instance : CoeFun (Pen K) (fun _=>K→K):=⟨Pen.fn⟩

def allK (K:Type):K→Prop:=fun _=>True

theorem world (K:Type) [Field K]:Base (allK K):=
  ⟨trivial,trivial,fun _ _=>trivial,fun _ _=>trivial,fun _ _=>trivial⟩

theorem Pen.flux (P:Pen K) (S:K→Prop):Flux S P.fn where
  sub _ _:=P.sub _ _
  mul _ _:=P.mul _ _

def Pen.quiet (P:Pen K) (S:K→Prop):Prop:=∀⦃x⦄,S x→P x=0
def Pen.stable (P:Pen K) (S:K→Prop):Prop:=∀⦃x⦄,S x→S (P x)
def Pen.matching (P Q:Pen K) (S:K→Prop):Prop:=∀⦃x⦄,S x→P x=Q x

variable {P Q:Pen K}

theorem Pen.zero (P:Pen K):P 0=0:=(P.flux _).zero (world _)
theorem Pen.one (P:Pen K):P 1=0:=(P.flux _).one (world _)
theorem Pen.add (P:Pen K) (x y:K):P (x+y)=P x+P y:=(P.flux _).plus (world _) trivial trivial
theorem Pen.neg (P:Pen K) (x:K):P (-x) = -P x:=by
  rw [show -x=0-x by grind,P.sub,P.zero];grind
theorem Pen.two (P:Pen K):P 2=0:=by rw [show (2:K)=1+1 by grind,P.add,P.one];grind

def Pen.null (K:Type) [Field K]:Pen K where
  fn _:=0
  sub _ _:=by grind
  mul _ _:=by grind

def Pen.plus (P Q:Pen K) (a:K):Pen K where
  fn x:=P x+a*Q x
  sub x y:=by rw [P.sub,Q.sub];grind
  mul x y:=by rw [P.mul,Q.mul];grind

def Pen.minus (P Q:Pen K) (a:K):Pen K where
  fn x:=P x-a*Q x
  sub x y:=by rw [P.sub,Q.sub];grind
  mul x y:=by rw [P.mul,Q.mul];grind

def Pen.bracket (P Q:Pen K):Pen K where
  fn x:=P (Q x)-Q (P x)
  sub x y:=by rw [P.sub,Q.sub,P.sub,Q.sub];grind
  mul x y:=by rw [P.mul,Q.mul,P.add,Q.add,P.mul,P.mul,Q.mul,Q.mul];grind

theorem Pen.quiet.gen (a:P.quiet S) (b:∀i∈l,P i=0):P.quiet (Gen S l):=by
  have k:Below (Gen S l) (fixedBy (allK K) P.fn):=
    Gen.into ((P.flux _).fixed (world _)) (fun _ u=>⟨trivial,a u⟩)
      (fun i h=>⟨trivial,b i h⟩)
  exact fun _ h=>(k h).2

theorem Pen.quiet.dep (q:P.quiet S) (ch:Unramified K) (b:Base S) (d:Dep S x):P x=0:=
  (P.flux _).algebraic ch b (world _) (fun _ _=>trivial) trivial (fun _ e=>q e) d

theorem Pen.quiet.nest (a:P.quiet S) (i:Below F S):P.quiet F:=fun _ h=>a (i h)

theorem Pen.quiet.add (a:P.quiet F) (b:Q.quiet F) (x:K):(P.plus Q x).quiet F:=by
  intro i h;change P i+x*Q i=0;rw [a h,b h];grind

theorem Pen.quiet.sub (a:P.quiet F) (b:Q.quiet F) (x:K):(P.minus Q x).quiet F:=by
  intro i h;change P i-x*Q i=0;rw [a h,b h];grind

theorem Pen.quiet.com (a:P.quiet F) (b:Q.quiet F):(P.bracket Q).quiet F:=by
  intro i h;change P (Q i)-Q (P i)=0;rw [a h,b h,P.zero,Q.zero];grind

theorem Pen.matching.gen (a:P.matching Q F) (b:∀i∈l,P i=Q i):P.matching Q (Gen F l):=by
  have m:(P.minus Q 1).quiet F:=by
    intro i h;change P i-1*Q i=0;rw [a h];grind
  have n:∀i∈l,(P.minus Q 1) i=0:=by
    intro i h;change P i-1*Q i=0;rw [b i h];grind
  intro i h
  have c:P i-1*Q i=0:=m.gen n h
  grind

theorem Pen.matching.dep (a:P.matching Q F) (ch:Unramified K) (b:Base F)
    (d:Dep F x):P x=Q x:=by
  have m:(P.minus Q 1).quiet F:=by
    intro i h;change P i-1*Q i=0;rw [a h];grind
  have c:P x-1*Q x=0:=m.dep ch b d
  grind
end
end Array101.Swift
