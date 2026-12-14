import AperturePromontory101
/- Transport in any fixed characteristic. Rational functions on one pair are evaluated on each free pair. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Sundial (Coeff)
variable {f g P Q:K×K→K}
theorem as_fraction (s:Base T) (h:Gen T [x,y] i) :
    ∃f g:K×K→K,Coeff T f ∧ Coeff T g ∧ g (x,y)≠0 ∧ f (x,y)=i*g (x,y):=by
  obtain ⟨f,g,a,b,c,d⟩:=Sundial.as_fraction s h
  exact ⟨_,_,a,b,c,d.symm⟩

theorem material (m:Coeff T f) (x y:K) : Gen T [x,y] (f (x,y)):=by
  induction m with
  | lit p=>exact Gen.sub _ _ p
  | fst=>exact Gen.has T (by simp)
  | snd=>exact Gen.has T (by simp)
  | sub _ _ a b=>exact (Gen.base _ _).sub a b
  | mul _ _ a b=>exact (Gen.base _ _).mul a b

theorem across (s:Base S) (p:Free S [x,y]) (m:Coeff S f) (e:f (z,w)≠0) : f (x,y)≠0:=
  fun h=>e (m.rigid s p h _)

def Carries (S:K→Prop) (x y z w i j:K) :=
  ∃f g:K×K→K,Coeff S f ∧ Coeff S g ∧ g (x,y)≠0 ∧
    f (x,y)=i*g (x,y) ∧ g (z,w)≠0 ∧ f (z,w)=j*g (z,w)

theorem Carries.back (c:Carries S x y z w i j):Carries S z w x y j i:=by
  obtain ⟨f,g,p,q,u,v,h,d⟩:=c
  exact ⟨_,_,p,q,h,d,u,v⟩

theorem Carries.loc (c:Carries S x y z w i j):Gen S [x,y] i:=by
  obtain ⟨f,g,p,q,u,v,_⟩:=c
  have m:=(Gen.base S [x,y]).mul (material p x y) ((Gen.base _ _).inv (material q x y) u)
  rwa [v,Semiring.mul_assoc,Field.mul_inv_cancel u,Semiring.mul_one] at m

theorem Carries.specific (c:Carries S x y z w i j) (s:Base S) (p:Free S [x,y])
    (cf:Coeff S f) (cg:Coeff S g) (e:f (x,y)=i*g (x,y)) : f (z,w)=j*g (z,w):=by
  obtain ⟨F,G,l,m,_,v,t,h⟩:=c
  have a:=(cf.mul m).sub (l.mul cg)
  have q:=a.rigid s p (by simp only [e,v];grind) (z,w)
  change f (z,w)*G (z,w)-F (z,w)*g (z,w)=0 at q
  rw [h] at q
  grind

theorem Carries.unique (c:Carries S x y z w i j) (s:Base S) (p:Free S [x,y])
    (d:Carries S x y z w i u):j=u:=by
  obtain ⟨f,g,m,n,_,v,t,h⟩:=d
  have a:=c.specific s p m n v
  grind

theorem Carries.sub (c:Carries S x y z w i j) (d:Carries S x y z w u v):
    Carries S x y z w (i-u) (j-v):=by
  obtain ⟨f,g,m,n,h,t,r,b⟩:=c
  obtain ⟨F,G,l,a,d,e,k,o⟩:=d
  refine ⟨_,_,(m.mul a).sub (l.mul n),n.mul a,?_,?_,?_,?_⟩ <;> grind

theorem Carries.mul (c:Carries S x y z w i j) (d:Carries S x y z w u v):
    Carries S x y z w (i*u) (j*v):=by
  obtain ⟨f,g,m,n,h,t,r,b⟩:=c
  obtain ⟨F,G,l,a,d,e,k,o⟩:=d
  refine ⟨_,_,m.mul l,n.mul a,?_,?_,?_,?_⟩ <;> grind

theorem transported (s:Base S) (q:Free S [z,w]) (e:Gen S [x,y] i):
    ∃j,Carries S x y z w i j:=by
  obtain ⟨f,g,r,t,u,p⟩:=as_fraction s e
  have n:=across s q t u
  exact ⟨f (z,w)*(g (z,w))⁻¹,_,_,r,t,u,p,n,
    by rw [Semiring.mul_assoc,CommSemiring.mul_comm _ (g (z,w)),Field.mul_inv_cancel n,Semiring.mul_one]⟩

structure Rebase (S:K→Prop) (x y z w:K) (θ:K→K):Prop where
  base:Base S
  lo:Free S [x,y]
  hi:Free S [z,w]
  val:∀{i},Gen S [x,y] i→Carries S x y z w i (θ i)

theorem rebase (s:Base S) (p:Free S [x,y]) (q:Free S [z,w]):∃θ,Rebase S x y z w θ:=by
  let f (v:K):= @dite K (Gen S [x,y] v) (propDecidable _)
    (fun t=>choose (transported s q t)) (fun _=>0)
  exact ⟨f,s,p,q,fun {i} h=>by unfold f;rw [dif_pos h];exact choose_spec (transported s q h)⟩

variable {θ:K→K}

theorem Rebase.fx (c:Rebase S x y z w θ) : θ x=z:=
  (c.val (Gen.has S (by simp))).unique c.base c.lo
    ⟨_,_,.fst,.lit c.base.one,by grind,by grind,by grind,by grind⟩

theorem Rebase.fy (c:Rebase S x y z w θ) : θ y=w:=
  (c.val (Gen.has S (by simp))).unique c.base c.lo
    ⟨_,_,.snd,.lit c.base.one,by grind,by grind,by grind,by grind⟩

theorem Rebase.stable (c:Rebase S x y z w θ) (h:S i) : θ i=i:=
  (c.val (Gen.sub S _ h)).unique c.base c.lo
    ⟨_,_,.lit h,.lit c.base.one,by grind,by grind,by grind,by grind⟩

theorem Rebase.sub (c:Rebase S x y z w θ) (m:Gen S [x,y] i) (n:Gen S [x,y] j):
    θ (i-j)=θ i-θ j:=
  (c.val ((Gen.base _ _).sub m n)).unique c.base c.lo ((c.val m).sub (c.val n))

theorem Rebase.mul (c:Rebase S x y z w θ) (m:Gen S [x,y] i) (n:Gen S [x,y] j):
    θ (i*j)=θ i*θ j:=
  (c.val ((Gen.base _ _).mul m n)).unique c.base c.lo ((c.val m).mul (c.val n))

theorem Rebase.out (c:Rebase S x y z w θ) (m:Gen S [x,y] i) :
    Gen S [z,w] (θ i):=(c.val m).back.loc

end
end Aperture101.Motion
