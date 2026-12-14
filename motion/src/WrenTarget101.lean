import SwiftFlight101
namespace Array101.Wren
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

variable {P Q H D:Pen K} {p q o:Mark K} {Y:K→K}

variable {g:Role→Mark K} {i₁ i₂ i₃:Role} {σ τ ρ η:K}

def Rise (F:K→Prop) (p:Mark K):Prop:=
  ¬(Dep (Gen F [p.x,p.y,p.u,p.v]) p.l ∧ Dep (Gen F [p.x,p.y,p.u,p.v]) p.m)

def Narrow (F:K→Prop) (p:Mark K):Prop:=
   Dep (Gen F [p.x,p.y,p.u]) p.v ∨ Dep (Gen F [p.x,p.y]) p.u

def Six (K:Type) [Field K]:Prop:=
  ∀{F:K→Prop},Base F→(∀i,Dep F i→F i)→
  ∀{T:K→Prop},Base T→∀D:Diff T,Below F T→(∀i,F i→F (D.fn i))→
  ∀g:Role→Mark K,
  (∀i,T (g i).x ∧ T (g i).y ∧ (g i).u=D.fn (g i).x ∧ (g i).v=D.fn (g i).y ∧
     (g i).l=D.fn (g i).u ∧ (g i).m=D.fn (g i).v)→
  (∀i,Free F [(g i).x,(g i).y])→
  (∀i j:Role,i≠j→Separate F (g i) (g j))→
  (∀i,High F (g i))→
  (∀i j:Role,i≠j→(g i).x≠(g j).x)→
  ∀s t:K,(∀i,(g i).y=s*(g i).x+t)→
  Free F [s,t,D.fn s,D.fn t,(g .A).x,(g .B).x]

def Seven (K:Type) [Field K]:Prop:=
  ∀{F:K→Prop},Base F→(∀i,Dep F i→F i)→
  ∀{T:K→Prop},Base T→∀D:Diff T,Below F T→(∀i,F i→F (D.fn i))→
  ∀g:Role→Mark K,
  (∀i,T (g i).x ∧ T (g i).y ∧ (g i).u=D.fn (g i).x ∧ (g i).v=D.fn (g i).y ∧
     (g i).l=D.fn (g i).u ∧ (g i).m=D.fn (g i).v)→
  (∀i,Free F [(g i).x,(g i).y])→
  (∀i j:Role,i≠j→Separate F (g i) (g j))→
  (∀i,High F (g i))→
  (∀i j:Role,i≠j→(g i).x≠(g j).x)→
  ∀s t:K,(∀i,(g i).y=s*(g i).x+t)→
  (∀i,Rise F (g i))→Narrow F (g .A)→
  Free F [s,t,(g .A).x,(g .B).x,(g .C).x]→
  Free F [s,t,D.fn s,D.fn t,(g .A).x,(g .B).x,(g .C).x]
end
end Array101.Wren
