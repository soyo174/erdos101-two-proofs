import ApertureDesert101
/- A plane curve cannot contain an affine line of a transcendental direction; an elementary two-slices certificate. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Glint Meridian
open Sundial (Unary)
variable {F:ChartCoef K} {P:Nat→Nat→K} {g:K→K} {h:Nat→K→K}
  {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ z₁ z₂ w₁ w₂ c₁ c₂ d₁ d₂:K}

theorem algebraic (s:Base S):Base (Dep S):=by
  have pair {x y:K} (u:Dep S x) (v:Dep S y) {z:K} (h:Gen S [x,y] z):Dep S z:=
    (finite_gen (l:=[x,y]) s (by simp [u,v])).dep s (Gen.base _ _) h
  exact ⟨(FiniteOver.self S).dep s s s.zero,(FiniteOver.self S).dep s s s.one,
    fun p q=>pair p q ((Gen.base _ _).sub (Gen.has _ (by simp)) (Gen.has _ (by simp))),
    fun p q=>pair p q ((Gen.base _ _).mul (Gen.has _ (by simp)) (Gen.has _ (by simp))),
    fun p v=>pair p p ((Gen.base _ _).inv (Gen.has _ (by simp)) v)⟩

theorem sweep_unary (s:Base S) (p:∀i<n,Unary S (h i)) (q:Unary S g):
    Unary S (fun w=>stripe n (fun i=>h i w) (g w)):=by
  induction n generalizing h with
  | zero=>exact .const s.zero
  | succ n ih=>
    have b:=Sundial.unary s
    have c:=ih (h:=fun i=>h (i+1)) (fun i v=>p _ (by omega))
    have z:=b.sub (p 0 (by omega)) (b.sub b.zero (b.mul c q))
    simpa only [stripe,show ∀u v:K,u-(0-v)=u+v by intros;grind] using z

def wall (n:Nat) (P:Nat→Nat→K) (x y:K):=stripe n (fun i=>stripe n (P i) y) x

theorem wall_unary {l:K→K} (s:Base S) (p:∀i<n,∀j<n,S (P i j))
    (a:Unary S g) (b:Unary S l):Unary S (fun w=>wall n P (g w) (l w)):=by
  apply sweep_unary (h:=fun i w=>stripe n (P i) (l w)) s _ a
  intro i u
  exact sweep_unary (h:=fun j _=>P i j) s (fun j v=>.const (p _ u _ v)) b

theorem two_slices (ch:Unramified K) (a:∃i<n,∃j<n,P i j≠0):
    ∃p q:Nat,p<q ∧ ∃v:K,wall n P (p:K) v≠0 ∧ wall n P (q:K) v≠0:=by
  obtain ⟨i,h,j,z,b⟩:=a
  obtain ⟨l,_,r⟩:=few_roots (u₀:=P i) ⟨j,z,b⟩
  obtain ⟨m,c⟩:=ch.beyond l
  have d:stripe n (P i) (m:K)≠0:=fun u=>c _ .refl (r _ u)
  obtain ⟨t,_,w⟩:=few_roots (u₀:=fun i=>stripe n (P i) (m:K)) ⟨i,h,d⟩
  obtain ⟨k,v⟩:=ch.beyond t
  exact ⟨k,k+1,by omega,(m:K),fun u=>v _ .refl (w _ u),
    fun u=>v _ (Nat.le_succ _) (w _ u)⟩

theorem wall_pin (ch:Unramified K) (s:Base S) (t:Base T) (j:Below S T)
    (k:∀i<n,∀j<n,S (P i j)) (f:∃i<n,∃j<n,P i j≠0)
    (g:¬Dep S x) (r:T x) (l:T a) (p:wall n P z (a-x*z)=0):Dep T z:=by
  apply Classical.byContradiction
  intro e
  have h:=wall_unary t (P:=P) (n:=n) (fun i u o v=>j (k _ u _ v)) (.variableZ t)
    ((Sundial.unary t).sub (.const l) ((Sundial.unary t).mul (.const r) (.variableZ t)))
  have every:=h.rigid t e p
  obtain ⟨m,n',u,v,d,d'⟩:=two_slices ch f
  have at₂ (m:Nat) (d:wall n P (m:K) v≠0):Dep S (a-x*(m:K)):=by
    apply Classical.byContradiction
    intro b
    exact d ((wall_unary s k (.const (natural s m)) (.variableZ s)).rigid
      s b (every (m:K)) v)
  have o:=algebraic s
  have nz:(n':K)-(m:K)≠0:=by have:=ch.ne u;grind
  have j₁:=o.mul (o.sub (at₂ m d) (at₂ n' d')) (o.inv (o.sub (natural o n') (natural o m)) nz)
  have v₁:a-x*(m:K)-(a-x*(n':K))=x*((n':K)-(m:K)):=by grind
  rw [v₁,Semiring.mul_assoc,Field.mul_inv_cancel nz,Semiring.mul_one] at j₁
  exact g j₁

end Ridge
end
end Aperture101.Motion
