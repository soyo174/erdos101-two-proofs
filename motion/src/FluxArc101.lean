import FluxFuncs101
import ApertureLayersPoly101
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
attribute [local instance] Ring.intCast Semiring.natCast
variable {T S:K→Prop} {b₀ c₀ k:K} {f g:K×K→K} {F G:K→K}

theorem twob (s:Base S):S (2:K):=by
  rw [show (2:K)=1+1 by grind]
  exact s.add s.one s.one

theorem include_coeff (p:Coeff T f) (q:Below T S): Coeff S f:=by
  induction p with
  | lit a=>exact .lit (q a)
  | fst=>exact .fst
  | snd=>exact .snd
  | sub _ _ j k=>exact .sub j k
  | mul _ _ j k=>exact .mul j k

theorem plus (s:Base S) (p:Coeff S f) (q:Coeff S g):
    Coeff S (fun v=>f v+g v):=by
  rw [show (fun v=>f v+g v)=(fun v=>f v-(0-g v)) by funext;grind]
  exact p.sub ((Coeff.lit s.zero).sub q)

/-- Generic and special values of a one-parameter rational arc regular at zero. -/
def Arc (S:K→Prop) (z x y:K) := ∃f g:K→K, Unary S f ∧ Unary S g ∧
  g 0≠0 ∧ f z=x*g z ∧ f 0=y*g 0

theorem Arc.const (s:Base S) (z:K) (m:S x) : Arc S z x x :=
  ⟨_,_,.const m,.const s.one,by grind,by grind,by grind⟩

theorem Arc.parameter (s:Base S) (z:K):Arc S z z 0 :=
  ⟨_,_,.variableZ s,.const s.one,by grind,by grind,by grind⟩

theorem Arc.nz (p:Arc S z x y) (s:Base S) (d:¬Dep S z) (n:y≠0):x≠0:=by
  obtain ⟨f,g,h,_,k,o,r⟩:=p
  intro e
  have t:=h.rigid s d (by grind) 0
  grind

theorem Arc.inv (p:Arc S z x y) (s:Base S) (d:¬Dep S z) (n:y≠0): Arc S z x⁻¹ y⁻¹:=by
  have b:=Field.inv_mul_cancel (p.nz s d n)
  obtain ⟨f,g,h,t,k,o,r⟩:=p
  have c:=Field.inv_mul_cancel n
  exact ⟨_,_,t,h,by grind,by grind,by grind⟩

theorem Arc.sub (p:Arc S z x y) (q:Arc S z t u) (s:Base S): Arc S z (x-t) (y-u):=by
  obtain ⟨f,g,h,k,l,i,j⟩:=p
  obtain ⟨a,b,r,v,m,w₁,w₂⟩:=q
  have o:=unary s
  exact ⟨_,_,o.sub (o.mul h v) (o.mul r k),o.mul k v,by grind,by grind,by grind⟩

theorem Arc.mul (p:Arc S z x y) (q:Arc S z t u) (s:Base S): Arc S z (x*t) (y*u):=by
  obtain ⟨f,g,h,k,l,i,j⟩:=p
  obtain ⟨a,b,r,v,m,w₁,w₂⟩:=q
  have o:=unary s
  exact ⟨_,_,o.mul h r,o.mul k v,by grind,by grind,by grind⟩

theorem Arc.add (p:Arc S z x y) (q:Arc S z t u) (s:Base S): Arc S z (x+t) (y+u):=by
  rw [show x+t=x-(0-t) by grind,show y+u=y-(0-u) by grind]
  exact p.sub ((Arc.const s z s.zero).sub q s) s

theorem along (h:Coeff S f) (s:Base S) (p:Arc S z x y) (q:Arc S z t u):
    Arc S z (f (x,t)) (f (y,u)):=by
  induction h with
  | lit a=>exact .const s z a
  | fst=>exact p
  | snd=>exact q
  | sub _ _ j k=>exact j.sub k s
  | mul _ _ j k=>exact j.mul k s

def bend (c b z:K):=c*z*z*(2+b*z)⁻¹

theorem bending (s:Base S) (d:¬Dep S z) (a:S c₀) (b:S b₀) (e:(2:K)≠0):
    Arc S z (bend c₀ b₀ z) 0 ∧ bend c₀ b₀ z*(2+b₀*z)=c₀*z*z:=by
  have t:=Arc.parameter s z
  have h:Arc S z (2+b₀*z) 2:=by
    have w:=(Arc.const s z (twob s)).add ((Arc.const s z b).mul t s) s
    rw [show (2:K)+b₀*0=2 by grind] at w
    exact w
  have n:=h.nz s d e
  constructor
  · have m:=((Arc.const s z a).mul t s).mul t s
    have p:=m.mul (h.inv s d e) s
    rw [show c₀*0*0*(2:K)⁻¹=0 by grind] at p
    exact p
  · unfold bend;have:=Field.inv_mul_cancel n;grind

end
end Array101.Flux
#print axioms Array101.Flux.bending
#print axioms Array101.Flux.along
