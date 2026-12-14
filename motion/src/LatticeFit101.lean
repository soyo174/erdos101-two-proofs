import LatticeCross101
namespace Array101.Lattice
open Lean.Grind Aperture101.Motion
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
open Array101.Pearl
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Ring.intCast Semiring.natCast
variable {K:Type} [Field K] {S:K→Prop} {x y z w i j t u v a b c d f g:K}
  {p q r:K×K→K} {X Y:K→K→K} {n m k:Nat}

def mixed (X:K→K→K) (x y:K) := X (x+2) (y+2)-X (x+2) y-X x (y+2)+X x y

def Fits (X Y:K→K→K) (x y:K):Prop:=X x y=Y x y ∧ X (x+2) y=Y (x+2) y ∧
  X x (y+2)=Y x (y+2) ∧ X (x+2) (y+2)=Y (x+2) (y+2)

def QuadValues (S:K→Prop) (X:K→K→K) (x y:K) :Prop:=
  S (X x y) ∧ S (X (x+2) y) ∧ S (X x (y+2)) ∧ S (X (x+2) (y+2))

theorem mixed_in (s:Base S) (g:QuadValues S X x y):S (mixed X x y):=
  s.add (s.sub (s.sub g.2.2.2 g.2.1) g.2.2.1) g.1

theorem fit (h:Unramified K) (s:Base S) (sx:S x) (sy:S y)
    (u:QuadValues S X x y) (v:QuadValues S Y x y) (m:mixed X x y=mixed Y x y):
    ∃t a b:K,S t ∧ S a ∧ S b ∧ Fits X (fun x y=>t+a*x+b*y+Y x y) x y:=by
  let Z:=fun x y=>X x y-Y x y
  let a:=(Z (x+2) y-Z x y)*2⁻¹
  let b:=(Z x (y+2)-Z x y)*2⁻¹
  have i:=s.inv (Flux.twob s) (two h)
  have c:S (Z x y):=s.sub u.1 v.1
  have sa:S a:=s.mul (s.sub (s.sub u.2.1 v.2.1) c) i
  have sb:S b:=s.mul (s.sub (s.sub u.2.2.1 v.2.2.1) c) i
  have ih:=Field.mul_inv_cancel (two h)
  have eq:2*a=Z (x+2) y-Z x y:=by unfold a;grind
  have er:2*b=Z x (y+2)-Z x y:=by unfold b;grind
  refine ⟨_,_,_,s.sub (s.sub c (s.mul sa sx)) (s.mul sb sy),sa,sb,?_⟩
  unfold mixed at m
  unfold Fits
  unfold Z at eq er ⊢
  grind

theorem samples (s:Base S) (sx:S x) (sy:S y)
    (u:∀x y,S x→S y→S (X x y)): QuadValues S X x y:=
  ⟨u _ _ sx sy,u _ _ (s.add sx (Flux.twob s)) sy,u _ _ sx (s.add sy (Flux.twob s)),
   u _ _ (s.add sx (Flux.twob s)) (s.add sy (Flux.twob s))⟩

theorem interpolate (h:Unramified K) (s:Base S) (sx:S x) (sy:S y)
    (u:QuadValues S X x y) (v:QuadValues S Y x y):
    ∃u v a b c d f g:K,S u ∧ S v ∧ S a ∧ S b ∧ S c ∧ S d ∧ S f ∧ S g ∧
      Fits X (xfield u a b f g) x y ∧ Fits Y (yfield v c d f g) x y:=by
  have i:=s.inv (Flux.twob s) (two h)
  let f:=mixed Y x y*2⁻¹*2⁻¹
  let g:=mixed X x y*2⁻¹*2⁻¹
  have sf:S f:=s.mul (s.mul (mixed_in s v) i) i
  have sg:S g:=s.mul (s.mul (mixed_in s u) i) i
  have c (x y:K) (a:S x) (b:S y) : S (f*x+g*y):=s.add (s.mul sf a) (s.mul sg b)
  have ih:=Field.mul_inv_cancel (two h)
  have d:4*g=mixed X x y:=by unfold g;grind
  have e:4*f=mixed Y x y:=by unfold f;grind
  obtain ⟨u₀,a,b,su,sa,sb,p⟩:=fit h s sx sy u
    (samples s sx sy (fun x y a b=>s.mul (c x y a b) a)) (by unfold mixed at d ⊢;grind)
  obtain ⟨v₀,c,d,sv,sc,sd,q⟩:=fit h s sx sy v
    (samples s sx sy (fun x y a b=>s.mul (c x y a b) b)) (by unfold mixed at e ⊢;grind)
  exact ⟨_,_,_,_,_,_,_,_,su,sv,sa,sb,sc,sd,sf,sg,p,q⟩

end
end Array101.Lattice
#print axioms Array101.Lattice.interpolate
