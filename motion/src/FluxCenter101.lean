import FluxScreen101
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
attribute [local instance] Ring.intCast Semiring.natCast
variable {T S:K→Prop} {b₀ c₀ k:K} {f g:K×K→K} {F G:K→K}

theorem eliminate {A B C p q r d e h:K}
    (l:A≠0∨B≠0∨C≠0) (n:p*e≠q*d)
    (u:A*p-B*q=C*r) (v:A*d-B*e=C*h):
    C≠0 ∧ A*(p*e-q*d)=C*(r*e-h*q) ∧ B*(p*e-q*d)=C*(r*d-h*p):=by
  have i:A*(p*e-q*d)=C*(r*e-h*q):=by grind
  have j:B*(p*e-q*d)=C*(r*d-h*p):=by grind
  have k:p*e-q*d≠0:=by grind
  refine ⟨?_,i,j⟩
  intro c
  have a:A*(p*e-q*d)=0:=by rw [i,c];grind
  have b:B*(p*e-q*d)=0:=by rw [j,c];grind
  grind

theorem transfer {A B C p q r d e h a b k:K}
    (l:A≠0∨B≠0∨C≠0) (n:p*e≠q*d)
    (u:A*p-B*q=C*r) (v:A*d-B*e=C*h)
    (w:A*a-B*b=C*k):
    (r*e-h*q)*a-(r*d-h*p)*b=(p*e-q*d)*k:=by
  obtain ⟨nc,i,j⟩:=eliminate l n u v
  have t:C*((r*e-h*q)*a-(r*d-h*p)*b-(p*e-q*d)*k)=0:=by
    rw [show C*((r*e-h*q)*a-(r*d-h*p)*b-(p*e-q*d)*k)=
      C*(r*e-h*q)*a-C*(r*d-h*p)*b-(p*e-q*d)*(C*k) by grind,←i,←j,←w]
    grind
  grind

theorem projection {A B C:K} (h:Unramified K) (s:Base T) (m:Coeff T f) (n:Coeff T g)
    (ng:g (z,w)≠0) (a:A≠0∨B≠0∨C≠0)
    (v:∀x y,A*f (x,y)-B*g (x,y)=C*(y*g (x,y)-x*f (x,y))):Origin T f g:=by
  have e:∃u v,T u∧T v∧g (u,v)≠0:=by
    apply Classical.byContradiction
    intro b
    exact ng (field_zero h n s (fun x y i j=>Classical.byContradiction
      (fun t=>b ⟨x,y,i,j,t⟩)) _ _)
  obtain ⟨p,q,d₀,e₀,t⟩:=e
  by_cases u:∃x y,T x∧T y∧f (x,y)*g (p,q)≠g (x,y)*f (p,q)
  · obtain ⟨x,y,r₀,n₀,ne⟩:=u
    have i:=on_base m s r₀ n₀
    have j:=on_base n s r₀ n₀
    have l:=on_base m s d₀ e₀
    have k:=on_base n s d₀ e₀
    have xy:=s.sub (s.mul n₀ j) (s.mul r₀ i)
    have pq:=s.sub (s.mul e₀ k) (s.mul d₀ l)
    refine ⟨_,_,_,s.sub (s.mul i k) (s.mul j l),s.sub (s.mul xy k) (s.mul pq j),
      s.sub (s.mul xy l) (s.mul pq i),.inl (by grind),?_⟩
    intro z w
    have r:=transfer a ne (v x y) (v p q) (v z w)
    grind
  exact constant_ray h s m n d₀ e₀ t
    (fun x y i j=>Classical.byContradiction fun z=>u ⟨_,_,i,j,z⟩)

theorem center {b:K}
    (ch:Unramified K) (s:Base T) (p:Free T [x,y]) (q:Free (Gen T [x,y]) [z,w])
    (oi:Gen T [x,y] i) (oa:Gen T [x,y] u) (ob:Gen T [x,y] b)
    (m:Coeff T f) (n:Coeff T g) (ng:g (z,w)≠0) (fj:f (z,w)=j*g (z,w))
    (h:((z-x)*j-(w-y))*((z-x)*u-(w-y)*b)+2*(j-i)*((z-x)*i-(w-y))=0):
    ∃c u v:K,T c∧T u∧T v∧(c≠0∨u≠0∨v≠0)∧∀z w:K,(c*z+u)*f (z,w)=(c*w+v)*g (z,w):=by
  have e:(2:K)≠0:=by
    have z:=ch 2 (by omega)
    simp only [Semiring.natCast_succ,Semiring.natCast_zero] at z
    grind
  have z₀:=(aim s p q oi oa ob m n ng fj h e).2
  have l:=Gen.base T [x,y]
  have M:=include_coeff m (Gen.sub T [x,y])
  have N:=include_coeff n (Gen.sub T [x,y])
  have a:Gen T [x,y] (2-b*x):=l.sub (twob l) (l.mul ob (Gen.has _ (by simp)))
  have b₀:Gen T [x,y] (2*i-b*y):=l.sub (l.mul (twob l) oi) (l.mul ob (Gen.has _ (by simp)))
  have v:Coeff (Gen T [x,y]) (fun p=>
      (2-b*x)*f p-(2*i-b*y)*g p-b*(p.2*g p-p.1*f p)):=
    .sub (.sub (.mul (.lit a) M) (.mul (.lit b₀) N))
      (.mul (.lit ob) (.sub (.mul .snd N) (.mul .fst M)))
  have r:=v.rigid l q (by
    change (2-b*x)*f (z,w)-(2*i-b*y)*g (z,w)-b*(w*g (z,w)-z*f (z,w))=0
    rw [fj];grind)
  refine projection (A:=2-b*x) (B:=2*i-b*y) (C:=b) ch s m n ng (by grind) ?_
  intro X Y;have z:=r (X,Y);grind

end
end Array101.Flux
#print axioms Array101.Flux.center
