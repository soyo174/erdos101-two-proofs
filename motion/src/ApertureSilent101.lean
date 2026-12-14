import ApertureLocus101
/- Derivations with ambient values. Constancy extends over every separable algebraic enlargement. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

structure Flux (S:K→Prop) (f:K→K):Prop where
  sub : ∀{x y}, S x → S y → f (x-y)=f x-f y
  mul : ∀{x y}, S x → S y → f (x*y)=f x*y+x*f y

variable {f g h:K→K}

theorem Diff.flux (D:Diff S): Flux S D.fn:=⟨D.sub,D.mul⟩

theorem Flux.zero (q:Flux S f) (s:Base S):f 0=0:=by
  have:=q.sub s.zero s.zero
  grind

theorem Flux.one (q:Flux S f) (s:Base S):f 1=0:=by
  have:=q.mul s.one s.one
  grind

theorem Flux.plus (q:Flux S f) (s:Base S) (a:S x) (b:S y):f (x+y)=f x+f y:=by
  rw [show x+y=x-(0-y) by grind,q.sub a (s.sub s.zero b),q.sub s.zero b,q.zero s]
  grind

theorem Flux.pow (q:Flux S f) (s:Base S) (a:S x) (n:Nat) :
    f (x^n)=prime x n*f x:=by
  induction n with
  | zero=>rw [prime,Semiring.pow_zero,q.one s];grind
  | succ n ih=>rw [Semiring.pow_succ,q.mul (power_in s a n) a,ih,prime];grind

theorem Flux.restrict (q:Flux S f) (r:Below T S):Flux T f:=
  ⟨fun a b=>q.sub (r a) (r b),fun a b=>q.mul (r a) (r b)⟩

theorem Flux.difference (q:Flux S f) (p:Flux S g) (a:K) : Flux S (fun x=>f x - a*g x) where
  sub u v:=by rw [q.sub u v,p.sub u v];grind
  mul u v:=by rw [q.mul u v,p.mul u v];grind

def fixedBy (S:K→Prop) (f:K→K) (x:K):=S x ∧ f x=0

theorem Flux.fixed (q:Flux S f) (s:Base S):Base (fixedBy S f):=by
  refine ⟨⟨s.zero,q.zero s⟩,⟨s.one,q.one s⟩,?_,?_,?_⟩
  · intro x y a b
    exact ⟨s.sub a.1 b.1,by rw [q.sub a.1 b.1,a.2,b.2];grind⟩
  · intro x y a b
    exact ⟨s.mul a.1 b.1,by rw [q.mul a.1 b.1,a.2,b.2];grind⟩
  intro x a n
  refine ⟨s.inv a.1 n,?_⟩
  have t:=q.mul a.1 (s.inv a.1 n)
  rw [Field.mul_inv_cancel n,a.2,q.one s] at t
  grind

theorem Flux.trim (q:Flux T f) (s:Base S) (t:Base T) (i:Below S T) (x₁:T x)
    (h:∀u,S u→f u=0) (b:Span S (powers x (n+1)) y) :
    T y ∧ ∃a,Span S (powers x n) a ∧ f y=a*f x:=by
  induction b with
  | zero=>exact ⟨t.zero,0,.zero,by rw [q.zero t,Semiring.zero_mul]⟩
  | use e=>
    obtain ⟨j,m,rfl⟩:=powers_in.mp e
    refine ⟨power_in t x₁ j,prime x j,?_,q.pow t x₁ _⟩
    cases j with
    | zero=>exact .zero
    | succ j=>
      rw [prime_succ]
      exact .smul (natural s _) (.use (powers_in.mpr ⟨j,by omega,rfl⟩))
  | sub _ _ j k=>
    obtain ⟨ty,a,u,p⟩:=j
    obtain ⟨tz,b,w,r⟩:=k
    exact ⟨t.sub ty tz,a-b,.sub u w,by rw [q.sub ty tz,p,r];grind⟩
  | @smul a b u _ j=>
    obtain ⟨ta,c,w,r⟩:=j
    exact ⟨t.mul (i u) ta,b*c,.smul u w,by rw [q.mul (i u) ta,h _ u,r];grind⟩

theorem Flux.algebraic (q:Flux T f) (c:Unramified K) (s:Base S) (t:Base T)
    (i:Below S T) (x₁:T x) (h:∀u,S u→f u=0) (a:Dep S x) : f x=0:=by
  obtain ⟨n,m,y⟩:=earliest a
  obtain ⟨_,b,u,e⟩:=q.trim s t i x₁ h y
  rw [q.pow t x₁,prime_succ] at e
  by_cases z:f x=0
  · exact z
  have v:b=((n+1:Nat):K)*x^n:=by grind
  have k:=c (n+1) (by omega)
  have t₀:=Span.smul (s.inv (natural s _) k) u
  rw [v,←Semiring.mul_assoc,Field.inv_mul_cancel k,Semiring.one_mul] at t₀
  exact (m n (by omega) t₀).elim

theorem Flux.over (q:Flux T f) (c:Unramified K) (t:Base T)
    (i:Below S T) (a:T x) (b:T y) (r:T z)
    (h:∀u,S u→f u=0) (v:f x=0) (w:f y=0) (j:Dep (Gen S [x,y]) z): f z=0:=by
  have l:Below (Gen S [x,y]) (fixedBy T f):=Gen.into (q.fixed t)
    (fun _ u=>⟨i u,h _ u⟩) (by simp [fixedBy,a,b,v,w])
  exact q.algebraic c (Gen.base _ _) t (fun _ u=>(l u).1) r (fun _ u=>(l u).2) j

theorem jacobian (c:Unramified K) (s:Base S) (p:Free S [x,y]) (d:Dep (Gen S [x,y]) z):
    ∃u v,Gen (Gen S [x,y]) [z] u ∧ Gen (Gen S [x,y]) [z] v ∧
      ∀T:K→Prop,Base T→Below S T→T x→T y→T z→
      ∀f:K→K,Flux T f→(∀a,S a→f a=0)→f z=u*f x+v*f y:=by
  let E:=Gen (Gen S [x,y]) [z]
  have e:=Gen.base (Gen S [x,y]) [z]
  have b:Below S E := (Gen.sub S _).trans (Gen.sub _ _)
  have ax:Gen S [x,y] x:=Gen.has _ (by simp)
  have ay:Gen S [x,y] y:=Gen.has _ (by simp)
  have cx:E x:=Gen.sub _ _ ax
  have cy:E y:=Gen.sub _ _ ay
  have cz:E z:=Gen.has _ (by simp)
  obtain ⟨P,a,px,py⟩:=pair_diff s p s.one s.zero
  obtain ⟨Q,t,qx,qy⟩:=pair_diff s p s.zero s.one
  obtain ⟨U,v⟩:=grow c (Gen.base _ _) P [z]
  obtain ⟨V,w⟩:=grow c (Gen.base _ _) Q [z]
  refine ⟨U.fn z,V.fn z,U.val cz,V.val cz,?_⟩
  intro T g j tx ty tz f tf kill
  have below:Below E T:=Gen.into g (Gen.into g j (by simp [tx,ty])) (by simp [tz])
  have m:=((tf.restrict below).difference U.flux (f x)).difference V.flux (f y)
  have h:=m.over c e b cx cy cz (by
    intro u i
    simp only [kill _ i,v (Gen.sub _ _ i),w (Gen.sub _ _ i),a _ i,t _ i]
    grind) (by simp only [v ax,w ax,px,qx];grind) (by simp only [v ay,w ay,py,qy];grind) d
  grind

end
end Aperture101.Motion
