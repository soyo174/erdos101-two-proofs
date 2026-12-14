import PalmRuler101
/- Rebuilt after loss of the finite affine-action layer. -/
namespace Array101.Affinity
open Lean.Grind
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 700000
structure Map (K : Type) [Field K] where
  m : K
  c : K
  nz : m ≠ 0

namespace Map
variable {K : Type} [Field K] {a b d : Map K} {x y : K}

def atX (a : Map K) (x : K) := a.m * x + a.c

instance : OfNat (Map K) 1 := ⟨⟨1,0,Ne.symm Field.zero_ne_one⟩⟩
instance : Mul (Map K) := ⟨fun a b => ⟨a.m*b.m,a.m*b.c+a.c,by
  have := a.nz; have := b.nz; grind⟩⟩
instance : Inv (Map K) := ⟨fun a => ⟨a.m⁻¹,-(a.m⁻¹*a.c),by
  have := Field.mul_inv_cancel a.nz; grind⟩⟩

theorem ext (p : a.m=b.m) (q : a.c=b.c) : a=b := by
  cases a; cases b; congr
theorem injective (e : a.atX x=a.atX y) : x=y := by
  unfold atX at e; have := a.nz; grind
theorem pair (e : a.atX x=b.atX x) (f : a.atX y=b.atX y) (n : x≠y) : a=b := by
  unfold atX at e f
  have z : (a.m-b.m)*(x-y)=0 := by grind
  have m : a.m=b.m := by grind
  exact ext m (by grind)
theorem scale (a b : Map K) : (a*b).m=a.m*b.m := rfl
theorem eval_mul (a b : Map K) (x : K) : (a*b).atX x=a.atX (b.atX x) := by
  change a.m*b.m*x+(a.m*b.c+a.c)=a.m*(b.m*x+b.c)+a.c; grind
theorem identity (x : K) : (1:Map K).atX x=x := by
  change 1*x+0=x; grind
theorem equal (e : ∀x, a.atX x=b.atX x) : a=b :=
  pair (e 0) (e 1) Field.zero_ne_one
theorem assoc (a b d : Map K) : a*b*d=a*(b*d) := by
  apply equal; intro i; simp only [eval_mul]
theorem one_mul (a : Map K) : 1*a=a := by
  apply equal; intro i; simp only [eval_mul,identity]
theorem mul_one (a : Map K) : a*1=a := by
  apply equal; intro i; simp only [eval_mul,identity]
theorem undo_at (a : Map K) (x : K) : a⁻¹.atX (a.atX x)=x := by
  have := Field.inv_mul_cancel a.nz
  change a.m⁻¹*(a.m*x+a.c)+ -(a.m⁻¹*a.c)=x; grind
theorem reduce_at (a : Map K) (x : K) : a.atX (a⁻¹.atX x)=x := by
  have := Field.mul_inv_cancel a.nz
  change a.m*(a.m⁻¹*x+ -(a.m⁻¹*a.c))+a.c=x; grind
theorem reduce (a : Map K) : a*a⁻¹=1 := by
  apply equal; intro i; rw [eval_mul,reduce_at,identity]
theorem back (a : Map K) : a⁻¹*a=1 := by
  apply equal; intro i; rw [eval_mul,undo_at,identity]
theorem undo (a b : Map K) : a*(a⁻¹*b)=b := by rw [←assoc,reduce,one_mul]
theorem undo_right (a b : Map K) : a*b⁻¹*b=a := by rw [assoc,back,mul_one]
theorem join (a b d : Map K) : a*b*(b⁻¹*d)=a*d := by rw [assoc,undo]
theorem cancel_right (e : b*a=d*a) : b=d := by
  have h := congrArg (fun x : Map K => x*a⁻¹) e
  simpa only [assoc,reduce,mul_one] using h
theorem cancel_left (e : a*b=a*d) : b=d := by
  have h := congrArg (fun x : Map K => a⁻¹*x) e
  simpa only [←assoc,back,one_mul] using h
end Map
end
end Array101.Affinity
