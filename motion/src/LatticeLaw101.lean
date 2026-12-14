import FluxCenter101
import PearlTouch101
namespace Array101.Lattice
open Lean.Grind Aperture101.Motion
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
open Array101.Pearl
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Ring.intCast Semiring.natCast
variable {K:Type} [Field K] {S:K→Prop} {x y z w i j t u v a b c d f g:K}
  {p q r:K×K→K} {X Y:K→K→K} {n m k:Nat}

def fraction (p r:K×K→K) (x y:K):=p (x,y)*(r (x,y))⁻¹

def Line (r:K×K→K) (X Y:K→K→K) :Prop:=∀x y a b d:K,
  r (x,y)≠0→r (x+a,y+b)≠0→r (x+d*a,y+d*b)≠0→
  a*(Y (x+d*a) (y+d*b)-(1-d)*Y x y-d*Y (x+a) (y+b))=
  b*(X (x+d*a) (y+d*b)-(1-d)*X x y-d*X (x+a) (y+b))

def Hit (r:K×K→K) (X Y:K→K→K) (x y:K) := r (x,y)≠0 ∧ X x y=0 ∧ Y x y=0

theorem two (h:Unramified K):(2:K)≠0:=by
  have z:=h 2 (by omega)
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at z
  grind

theorem project (r:K×K→K) (u v a b c d f g:K):
    Line r (xfield u a b f g) (yfield v c d f g):=by
  intro x y s t h _ _ _
  unfold yfield xfield
  grind

theorem Line.sub {U V:K→K→K} (p:Line r X Y) (q:Line r U V):
    Line r (fun x y=>X x y-U x y) (fun x y=>Y x y-V x y):=by
  intro x y a b d h i j
  have u:=p _ _ _ _ _ h i j
  have v:=q _ _ _ _ _ h i j
  grind

theorem Line.to (l:Line r X Y) (A:Hit r X Y x y) (B:Hit r X Y i j)
    (a:i=x+u) (b:j=y+v) (c:z=x+t*u) (e:w=y+t*v) (g:r (z,w)≠0):
    u*Y z w=v*X z w:=by
  obtain ⟨na,ax,ay⟩:=A
  obtain ⟨nb,bx,by'⟩:=B
  subst i j z w
  have:=l x y u v t na nb g
  grind

theorem Line.row (h:Unramified K) (l:Line r X Y)
    (A:Hit r X Y x y) (B:Hit r X Y (x+2) y) (p:r (z,y)≠0): Y z y=0:=by
  have a:=Field.mul_inv_cancel (two h)
  have b:=l.to (u:=2) (v:=0) (t:=(z-x)*2⁻¹) A B rfl (by grind) (by grind) (by grind) p
  grind

theorem Line.col (h:Unramified K) (l:Line r X Y)
    (A:Hit r X Y x y) (B:Hit r X Y x (y+2)) (p:r (x,z)≠0): X x z=0:=by
  have a:=Field.mul_inv_cancel (two h)
  have b:=l.to (u:=0) (v:=2) (t:=(z-y)*2⁻¹) A B (by grind) rfl (by grind) (by grind) p
  grind

end
end Array101.Lattice
#print axioms Array101.Lattice.Line.sub
#print axioms Array101.Lattice.project
