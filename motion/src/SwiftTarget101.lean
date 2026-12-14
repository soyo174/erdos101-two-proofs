import ApertureMotor101
namespace Array101.Swift
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v i j : K}
  {l l' : List K}

structure Mark (K:Type) where
  x:K
  y:K
  u:K
  v:K
  l:K
  m:K

def data (p:Mark K):List K:=[p.x,p.y,p.u,p.v,p.l,p.m]
def Own (F:K→Prop) (p:Mark K):K→Prop:=Gen F (data p)

def Separate (F:K→Prop) (p q:Mark K):Prop:=
  ∃l r:List K, l⊆data p ∧ r⊆data q ∧ Free F (l++r) ∧
    (∀i∈data p,Dep (Gen F l) i) ∧ (∀i∈data q,Dep (Gen F r) i)

def High (F:K→Prop) (p:Mark K):Prop:=
  ¬(Dep (Gen F [p.x,p.y]) p.u ∧ Dep (Gen F [p.x,p.y]) p.v)

def Target (K:Type) [Field K]:Prop:=
  ∀{F:K→Prop},Base F→(∀i,Dep F i→F i)→
  ∀{T:K→Prop},Base T→∀D:Diff T,Below F T→(∀i,F i→F (D.fn i))→
  ∀g:Role→Mark K,
  (∀i,T (g i).x ∧ T (g i).y ∧ (g i).u=D.fn (g i).x ∧ (g i).v=D.fn (g i).y ∧
     (g i).l=D.fn (g i).u ∧ (g i).m=D.fn (g i).v)→
  (∀i,Free F [(g i).x,(g i).y])→
  (∀i j:Role,i≠j→Separate F (g i) (g j))→
  (¬High F (g .A))→High F (g .B)→High F (g .C)→
  (∀i j:Role,i≠j→(g i).x≠(g j).x)→
  (∃s t:K,∀i,(g i).y=s*(g i).x+t)→
  ∃a b c:K,∃M:Motor K, F a ∧ F b ∧ F c ∧ (∀i∈M.script8,F i) ∧
    (a≠0∨b≠0∨c≠0) ∧
    ∀i,(b+c*(g i).y)*((g i).u-M.X (g i).x (g i).y)=
       (a+c*(g i).x)*((g i).v-M.Y (g i).x (g i).y)
end
end Array101.Swift
