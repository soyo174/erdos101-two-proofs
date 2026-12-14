import ApertureScaffold101
/- Two commuting partials on a finite algebraic velocity extension and their constant field. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {P Q:Diff T} {f:K→K} {i₁ j₁ p₁ p₂ q₁ q₂ x₁ y₁ z₁:K}

structure Duo (S T:K→Prop) (x y:K) (P Q:Diff T):Prop where
  ch:Unramified K
  base:Base S
  field:Base T
  sub:Below S T
  left:T x
  right:T y
  p0:∀i,S i→P.fn i=0
  q0:∀i,S i→Q.fn i=0
  px:P.fn x=1
  py:P.fn y=0
  qx:Q.fn x=0
  qy:Q.fn y=1
  alg:∀i,T i→Dep (Gen S [x,y]) i
  finite:∃l:List K,T=Gen S l

theorem Diff.bracket (s:Base T) (P Q:Diff T):
    Flux T (fun u=>P.fn (Q.fn u)-Q.fn (P.fn u)):=by
  constructor
  · intro i j a b
    rw [P.sub a b,Q.sub a b,P.sub (Q.val a) (Q.val b),Q.sub (P.val a) (P.val b)]
    grind
  intro i j a b
  rw [P.mul a b,Q.mul a b,P.add s (s.mul (Q.val a) b) (s.mul a (Q.val b)),
    Q.add s (s.mul (P.val a) b) (s.mul a (P.val b)),P.mul (Q.val a) b,P.mul a (Q.val b),
    Q.mul (P.val a) b,Q.mul a (P.val b)]
  grind

theorem Duo.commute (r:Duo S T x y P Q) (b:T z): P.fn (Q.fn z)=Q.fn (P.fn z):=by
  have j:=(Diff.bracket r.field P Q).over r.ch r.field r.sub r.left r.right b
      (fun i h=>by rw [r.p0 i h,r.q0 i h,P.zero r.field,Q.zero r.field];grind)
      (by rw [r.px,r.qx,P.zero r.field,Q.one r.field];grind)
      (by rw [r.py,r.qy,Q.zero r.field,P.one r.field];grind) (r.alg _ b)
  grind

theorem Duo.resolve (r:Duo S T x y P Q) (l:Flux T f) (quiet:∀i,S i→f i=0) (b:T z):
    f z=f x*P.fn z+f y*Q.fn z:=by
  have m:=(l.difference P.flux (f x)).difference Q.flux (f y)
  have j:=m.over r.ch r.field r.sub r.left r.right b
      (fun i h=>by rw [quiet i h,r.p0 i h,r.q0 i h];grind)
      (by rw [r.px,r.qx];grind) (by rw [r.py,r.qy];grind) (r.alg _ b)
  grind

theorem Duo.constant (r:Duo S T x y P Q) (b:T z) (i:P.fn z=0) (j:Q.fn z=0):Dep S z:=by
  apply Classical.byContradiction
  intro n
  obtain ⟨l,eq⟩:=r.finite
  have e:Below T (Gen S (z::l)):=by
    rw [eq]
    exact Gen.into (Gen.base _ _) (Gen.sub _ _)
      (fun i q=>Gen.has _ (List.mem_cons_of_mem _ q))
  obtain ⟨D,k,a⟩:=move_one r.ch r.base n (show z∈z::l by simp)
  have m:=r.resolve (D.flux.restrict e) k b
  rw [i,j,a] at m
  have d:=r.ch 1 (by decide)
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at d
  grind

abbrev JointField (S:K→Prop) (x y u v:K):=Gen (Gen S [x,y]) [u,v]

theorem exists_duo (ch:Unramified K) (s:Base S) (p:Free S [x,y])
    (u₀:Dep (Gen S [x,y]) u) (v₀:Dep (Gen S [x,y]) v):
    ∃P Q:Diff (JointField S x y u v),Duo S (JointField S x y u v) x y P Q:=by
  let W:=Gen S [x,y]
  have t:=Gen.base S [x,y]
  have a:W x:=Gen.has _ (by simp)
  have b:W y:=Gen.has _ (by simp)
  have k:Below W (JointField S x y u v):=Gen.sub _ _
  obtain ⟨P,o,p₀,p₁⟩:=pair_diff s p s.one s.zero
  obtain ⟨Q,l,q₀,q₁⟩:=pair_diff s p s.zero s.one
  obtain ⟨P',m⟩:=grow ch t P [u,v]
  obtain ⟨Q',n⟩:=grow ch t Q [u,v]
  have f:FiniteOver W (JointField S x y u v):=
    finite_gen t (by simp [W,u₀,v₀])
  refine ⟨P',Q',ch,s,Gen.base _ _,(Gen.sub S [x,y]).trans k,k a,k b,
    fun i h=>(m (Gen.sub S _ h)).trans (o i h),fun i h=>(n (Gen.sub S _ h)).trans (l i h),
    (m a).trans p₀,(m b).trans p₁,(n a).trans q₀,(n b).trans q₁,
    fun _ h=>f.dep t (Gen.base _ _) h,?_⟩
  exact ⟨[x,y,u,v],by unfold JointField; rw [←adjoin S x [y],adjoin,adjoin]⟩

theorem cubic_drop (t:Base T) (no:¬Dep T a) (b:T x) (c:T y) (d:T z) (e:T w)
    (q:x-a*(y-a*(z-a*w))=0):x=0 ∧ y=0 ∧ z=0 ∧ w=0:=by
  have n:a≠0:=by
    intro j
    exact no (by rw [j]; exact (FiniteOver.self T).dep t t t.zero)
  have r:=Sundial.unary t
  have v:=Sundial.Unary.variableZ t
  have p:=r.sub (Sundial.Unary.const d) (r.mul v (Sundial.Unary.const e))
  have u:=r.sub (Sundial.Unary.const c) (r.mul v p)
  have l:=r.sub (Sundial.Unary.const b) (r.mul v u)
  have v₀:=l.rigid t no q 0
  have v₁:=u.rigid t no (show y-a*(z-a*w)=0 by grind) 0
  have v₂:=p.rigid t no (show z-a*w=0 by grind) 0
  grind

def Hess (P Q:Diff T) (a u:K) :=
  P.fn (P.fn u)+a*(P.fn (Q.fn u)+P.fn (Q.fn u))+a*a*Q.fn (Q.fn u)

theorem Duo.along (r:Duo S T x y P Q) (v:Below T U) (k:Flux U f)
    (j:∀i,S i→f i=0) (fx:f x=1) (fy:f y=a) (fa:f a=0)
    (b:U a) (p:Base U) (h:T u):
    f u=P.fn u+a*Q.fn u ∧ f (f u)=Hess P Q a u ∧ U (f u):=by
  have law (z:K) (h:T z):f z=P.fn z+a*Q.fn z:=by
    rw [r.resolve (k.restrict v) j h,fx,fy,Semiring.one_mul]
  refine ⟨law u h,?_,?_⟩
  · rw [law u h,k.plus p (v (P.val h)) (p.mul b (v (Q.val h))),k.mul b (v (Q.val h)),
       law _ (P.val h),law _ (Q.val h),fa,←r.commute h]
    unfold Hess
    grind
  rw [law u h]
  exact p.add (v (P.val h)) (p.mul b (v (Q.val h)))

structure Straight (P Q:Diff T) (u v:K):Prop where
  vxx:P.fn (P.fn v)=0
  uxx:P.fn (P.fn u)=P.fn (Q.fn v)+P.fn (Q.fn v)
  vyy:Q.fn (Q.fn v)=P.fn (Q.fn u)+P.fn (Q.fn u)
  uyy:Q.fn (Q.fn u)=0

theorem Duo.straight (r:Duo S T x y P Q) (sub:Below T U) (k:Flux U f)
    (j:∀i,S i→f i=0) (fx:f x=1) (fy:f y=a) (fa:f a=0)
    (b:U a) (p:Base U) (no:¬Dep T a) (h:T u) (l:T v)
    (eq:f (f v-a*f u)=0):Straight P Q u v:=by
  obtain ⟨_,m,ju⟩:=r.along sub k j fx fy fa b p h
  obtain ⟨_,n,jv⟩:=r.along sub k j fx fy fa b p l
  rw [k.sub jv (p.mul b ju),k.mul b ju,m,n,fa] at eq
  unfold Hess at eq
  obtain ⟨i₀,i₁,i₂,i₃⟩:=cubic_drop r.field no (P.val (P.val l))
    (r.field.sub (P.val (P.val h)) (r.field.add (P.val (Q.val l)) (P.val (Q.val l))))
    (r.field.sub (Q.val (Q.val l)) (r.field.add (P.val (Q.val h)) (P.val (Q.val h))))
    (Q.val (Q.val h)) (by grind)
  exact ⟨i₀,by grind,by grind,i₃⟩

end
end Aperture101.Motion
