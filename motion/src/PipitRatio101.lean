import PipitSail101
namespace Array101.Pipit
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v : K}
  {l l' : List K}

open Aperture101.Motion.Pendulum
variable {P Q H D:Pen K} {X Y:Role→K} {m n k:Nat} {i j o:Role}


def rate (Q:Pen K) (x y:K):K:=(Q x-Q y)*(x-y)⁻¹

theorem rel (Q:Pen K) (x y:K) (n:x≠y):
    Q x-Q y=rate Q x y*(x-y):=by
  unfold rate
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (show x-y≠0 by grind),Semiring.mul_one]

theorem differential (d:∀i j:Role,i≠j→X i≠X j) (e:Q (cross X)=0):
    rate Q (X .A) (X .D)+rate Q (X .B) (X .C)=
    rate Q (X .B) (X .D)+rate Q (X .A) (X .C):=by
  have j:(X .A-X .D)*(X .B-X .C) = cross X*((X .B-X .D)*(X .A-X .C)):=by
    unfold Pendulum.cross Pendulum.ratio
    have a:=d .B .D (by simp)
    have b:=d .A .C (by simp)
    have f:=Field.mul_inv_cancel (show X .B-X .D≠0 by grind)
    have g:=Field.mul_inv_cancel (show X .A-X .C≠0 by grind)
    grind
  have deriv (x y z w:K) (m:x≠y) (n:z≠w):Q ((x-y)*(z-w))=
      (rate Q x y+rate Q z w)*((x-y)*(z-w)):=by
    rw [Q.mul,Q.sub,Q.sub,rel Q x y m,rel Q z w n]
    grind
  have p:=d .A .D (by simp)
  have q:=d .B .C (by simp)
  have v:=congrArg Q.fn j
  rw [deriv _ _ _ _ p q,Q.mul,e,deriv _ _ _ _ (d _ _ (by simp)) (d _ _ (by simp))] at v
  have k:(rate Q (X .A) (X .D)+rate Q (X .B) (X .C))*((X .A-X .D)*(X .B-X .C))=
         (rate Q (X .B) (X .D)+rate Q (X .A) (X .C))*((X .A-X .D)*(X .B-X .C)):=by
    rw [v,j]
    grind
  grind

theorem common (d:∀i j:Role,i≠j→X i≠X j) (e:P (cross X)=0) (e':Q (cross X)=0)
    (a:∀i,P (X i)=X i*Q (X i)):
    ∃c b:K,∀i,Q (X i)=c*X i+b:=by
  have l:=differential d e
  have t:=differential d e'
  have j (i k:Role) (c:i≠k):rate P (X i) (X k)=X i*rate Q (X i) (X k)+Q (X k):=by
    have m:=d _ _ c
    have r:=rel P _ _ m
    rw [a,a] at r
    have r':=rel Q _ _ m
    grind
  rw [j _ _ (by simp),j _ _ (by simp),j _ _ (by simp),j _ _ (by simp)] at l
  have n:=d .A .B (by simp)
  have m:=d .C .D (by simp)
  have g₁:=rel Q _ _ (d .A .D (by simp))
  have g₂:=rel Q _ _ (d .B .D (by simp))
  have g₃:=rel Q _ _ (d .A .C (by simp))
  have g₄:=rel Q _ _ (d .B .C (by simp))
  have b:rate Q (X .A) (X .D)=rate Q (X .A) (X .C):=by grind
  have b':rate Q (X .B) (X .D)=rate Q (X .B) (X .C):=by grind
  have b₀:rate Q (X .A) (X .D)=rate Q (X .B) (X .D):=by grind
  let c:=rate Q (X .A) (X .D)
  refine ⟨c,Q (X .D)-c*X .D,?_⟩
  intro i
  unfold c;cases i <;> grind

end
end Array101.Pipit
#print axioms Array101.Pipit.common