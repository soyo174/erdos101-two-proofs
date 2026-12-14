import FluxArc101
namespace Array101.Flux
open Lean.Grind Aperture101.Motion Array101.Spur
noncomputable section
set_option maxHeartbeats 2000000
variable {K:Type} [Field K] {x y z w t u i j r s:K} {a b c:K→K} {P Q:Jet K}

open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
attribute [local instance] Ring.intCast Semiring.natCast
variable {T S:K→Prop} {b₀ c₀ k:K} {f g:K×K→K} {F G:K→K}

theorem collide {a b f g:K}
    (nz:z≠0) (ng:g≠0) (e:(2:K)≠0) (v:w*(2+b*z)=(a-i*b)*z*z)
    (r:(z*f-(i*z+w)*g)*(z*a-(i*z+w)*b)+2*(f-i*g)*(z*i-(i*z+w))=0):
    a=i*b:=by
  let l:=z*a-(i*z+w)*b
  have rl:z*l=2*w:=by unfold l;grind
  have actual:(z*(f-i*g)-w*g)*l-2*w*(f-i*g)=0:=by unfold l;grind
  have cut:w*g*l=0:=by grind
  have zw:w=0:=by grind
  grind

theorem avoid_line (s:Base S) (q:Free S [z,w]) (sx:S x) (sy:S y) (si:S i):
    (z-x)*i-(w-y)≠0:=by
  intro h
  have r:Coeff S (fun v=> (v.1-x)*i-(v.2-y)):=
    .sub (.mul (.sub .fst (.lit sx)) (.lit si)) (.sub .snd (.lit sy))
  have n:(x-x)*i-(y+1-y)=0:=r.rigid s q h (x,y+1)
  grind

theorem flat {a b:K}
    (s:Base S) (q:Free S [z,w]) (sx:S x) (sy:S y) (si:S i)
    (a₁:S a) (b₁:S b) (m:Coeff S f) (n:Coeff S g)
    (p:g (x,y)≠0) (fj:f (z,w)=j*g (z,w))
    (h:((z-x)*j-(w-y))*((z-x)*a-(w-y)*b)+2*(j-i)*((z-x)*i-(w-y))=0)
    (e:(2:K)≠0):
    a=i*b:=by
  have X:Coeff S (fun v=>v.1-x):=.sub .fst (.lit sx)
  have Y:Coeff S (fun v=>v.2-y):=.sub .snd (.lit sy)
  have r:Coeff S (fun v=>
      ((v.1-x)*f v-(v.2-y)*g v)*((v.1-x)*a-(v.2-y)*b)+
      2*(f v-i*g v)*((v.1-x)*i-(v.2-y))):=
    plus s (.mul (.sub (.mul X m) (.mul Y n)) (.sub (.mul X (.lit a₁)) (.mul Y (.lit b₁))))
      (.mul (.mul (.lit (twob s)) (.sub m (.mul (.lit si) n))) (.sub (.mul X (.lit si)) Y))
  have u:=r.rigid s q (by change ((z-x)*f (z,w)-(w-y)*g (z,w))*_+_ =0;rw [fj];grind)
  have d:¬Dep S z:=by cases q;assumption
  let l:=bend (a-i*b) b z
  obtain ⟨arc,eq⟩:=bending s d (s.sub a₁ (s.mul si b₁)) b₁ e
  have o:=Arc.parameter s z
  have nz:z≠0:=by
    intro z0
    have b:Unary S (fun z=>z):=Unary.variableZ s
    have f:(1:K)=0:=b.rigid s d z0 1
    grind
  have ac:Arc S z (x+z) x:=by
    have v:=(Arc.const s z sx).add o s;rw [show x+0=x by grind] at v;exact v
  have bc:Arc S z (y+(i*z+l)) y:=by
    have v:=(Arc.const s z sy).add (((Arc.const s z si).mul o s).add arc s) s
    rw [show y+(i*0+0)=y by grind] at v;exact v
  have gg:=(along n s ac bc).nz s d p
  refine collide (f:=f (x+z,y+(i*z+l))) nz gg e eq ?_
  have d₀:=u (x+z,y+(i*z+l))
  simp only [show x+z-x=z by grind,show y+(i*z+l)-y=i*z+l by grind] at d₀
  exact d₀

theorem aim {b:K}
    (s:Base T) (p:Free T [x,y]) (q:Free (Gen T [x,y]) [z,w])
    (oi:Gen T [x,y] i) (oa:Gen T [x,y] u) (ob:Gen T [x,y] b)
    (m:Coeff T f) (n:Coeff T g) (ng:g (z,w)≠0) (fj:f (z,w)=j*g (z,w))
    (h:((z-x)*j-(w-y))*((z-x)*u-(w-y)*b)+2*(j-i)*((z-x)*i-(w-y))=0)
    (e:(2:K)≠0):
    u=i*b ∧ (2-b*x+b*z)*j=2*i-b*y+b*w:=by
  have sx:Gen T [x,y] x:=Gen.has _ (by simp)
  have sy:Gen T [x,y] y:=Gen.has _ (by simp)
  have b₀:=Gen.base T [x,y]
  have h₀:g (x,y)≠0:=fun bad=>ng (n.rigid s p bad (z,w))
  have c:=flat b₀ q sx sy oi oa ob (include_coeff m (Gen.sub T [x,y]))
    (include_coeff n (Gen.sub T [x,y])) h₀ fj h e
  have d:=avoid_line b₀ q sx sy oi
  rw [c] at h
  have k:((z-x)*i-(w-y))*((2-b*x+b*z)*j-(2*i-b*y+b*w))=0:=by grind
  exact ⟨c,by grind⟩

end
end Array101.Flux
#print axioms Array101.Flux.aim
