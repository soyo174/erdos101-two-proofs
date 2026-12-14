import ApertureChoice101
/- A concrete ultrapower of an arbitrary Lean.Grind.Field. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


variable (A : Ultra)

def agree (K : Type) : Setoid (Nat→K) where
  r := fun a b=>A.p (fun n=>a n=b n)
  iseqv := ⟨fun _=>A.all (fun _=>rfl),fun h=>A.more h (fun _ e=>e.symm),
    fun h g=>A.more (A.both h g) (fun _ p=>p.1.trans p.2)⟩

abbrev Cloud (A : Ultra) (K : Type) := Quotient (agree A K)

def mk (x : Nat→K) : Cloud A K := Quotient.mk _ x

omit [Field K] in
theorem agree_iff (x y : Nat→K) : mk A x=mk A y ↔ A.p (fun i=>x i=y i) :=
  ⟨Quotient.exact,fun h=>@Quotient.sound (Nat→K) (agree A K) x y h⟩

omit [Field K] in
theorem right (x y : Nat→K) (h : ∀n,x n=y n) : mk A x=mk A y :=
  congrArg (mk A) (funext h)

def unary (f : K→K) (a : Cloud A K) : Cloud A K :=
  Quotient.liftOn a (fun x=>mk A (fun n=>f (x n))) (fun u v h=>
    (agree_iff _ _ _).mpr (A.more (P:=fun i=>u i=v i) h (fun _ e=>congrArg f e)))

def binary (f : K→K→K) (a b : Cloud A K) : Cloud A K :=
  Quotient.liftOn₂ a b (fun x y=>mk A (fun n=>f (x n) (y n))) (fun u v x y h q=>
    (agree_iff _ _ _).mpr (A.more (A.both (P:=fun i=>u i=x i) (Q:=fun i=>v i=y i) h q)
      (fun n e=>show f (u n) (v n)=f (x n) (y n) by rw [e.1,e.2])))

instance cloudField : Field (Cloud A K) where
  add := binary A (·+·)
  mul := binary A (·*·)
  neg := unary A (-·)
  sub := binary A (·-·)
  natCast := ⟨fun n=>mk A (fun _=>(n:K))⟩
  intCast := ⟨fun n=>mk A (fun _=>(n:K))⟩
  ofNat := fun n=>⟨mk A (fun _=>OfNat.ofNat n)⟩
  nsmul := ⟨fun n=>unary A (fun a=>n•a)⟩
  zsmul := ⟨fun n=>unary A (fun a=>n•a)⟩
  npow := ⟨fun a n=>unary A (fun x=>x^n) a⟩
  zpow := ⟨fun a n=>unary A (fun x=>x^n) a⟩
  inv := unary A (·⁻¹)
  div := binary A (·/·)
  add_zero := by
    intro a;induction a using Quotient.inductionOn with
    | _ x => exact right A (fun n=>x n+0) x (fun _=>Semiring.add_zero _)
  add_comm := by
    intro a b;refine Quotient.inductionOn₂ a b ?_
    intro x y;exact right A (fun n=>x n+y n) (fun n=>y n+x n) (fun _=>Semiring.add_comm _ _)
  add_assoc := by
    intro a b c;refine Quotient.inductionOn₃ a b c ?_
    intro x y z;exact right A (fun n=>x n+y n+z n) (fun n=>x n+(y n+z n)) (fun _=>Semiring.add_assoc _ _ _)
  mul_assoc := by
    intro a b c;refine Quotient.inductionOn₃ a b c ?_
    intro x y z;exact right A (fun n=>x n*y n*z n) (fun n=>x n*(y n*z n)) (fun _=>Semiring.mul_assoc _ _ _)
  mul_one := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n*1) x (fun _=>Semiring.mul_one _)
  one_mul := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>1*x n) x (fun _=>Semiring.one_mul _)
  right_distrib := by
    intro a b c;refine Quotient.inductionOn₃ a b c ?_
    intro x y z;exact right A (fun n=>(x n+y n)*z n) (fun n=>x n*z n+y n*z n)
      (fun _=>Semiring.right_distrib _ _ _)
  mul_zero := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n*0) (fun _=>0) (fun _=>Semiring.mul_zero _)
  left_distrib := by
    intro a b c;refine Quotient.inductionOn₃ a b c ?_
    intro x y z;exact right A (fun n=>x n*(y n+z n)) (fun n=>x n*y n+x n*z n)
      (fun _=>Semiring.left_distrib _ _ _)
  zero_mul := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>0*x n) (fun _=>0) (fun _=>Semiring.zero_mul _)
  pow_zero := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n^(0:Nat)) (fun _=>1) (fun _=>Semiring.pow_zero _)
  pow_succ := by
    intro a m;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n^(m+1)) (fun n=>x n^m*x n) (fun _=>Semiring.pow_succ _ _)
  ofNat_succ := fun m=>right A (fun _=>(OfNat.ofNat (m+1):K)) (fun _=>OfNat.ofNat m + 1)
    (fun _=>Semiring.ofNat_succ m)
  ofNat_eq_natCast := fun m=>right A (fun _=>(OfNat.ofNat m:K)) (fun _=>(m:K))
    (fun _=>Semiring.ofNat_eq_natCast m)
  nsmul_eq_natCast_mul := by
    intro m a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>m•x n) (fun n=>(m:K)*x n) (fun _=>Semiring.nsmul_eq_natCast_mul _ _)
  neg_add_cancel := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=> -x n+x n) (fun _=>0) (fun _=>Ring.neg_add_cancel _)
  sub_eq_add_neg := by
    intro a b;refine Quotient.inductionOn₂ a b ?_
    intro x y;exact right A (fun n=>x n-y n) (fun n=>x n+ -y n) (fun _=>Ring.sub_eq_add_neg _ _)
  neg_zsmul := by
    intro m a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>(-m)•x n) (fun n=> -(m•x n)) (fun _=>Ring.neg_zsmul _ _)
  zsmul_natCast_eq_nsmul := by
    intro m a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>(m:Int)•x n) (fun n=>m•x n) (fun _=>Ring.zsmul_natCast_eq_nsmul _ _)
  intCast_ofNat := fun m=>right A (fun _=>((OfNat.ofNat m:Int):K)) (fun _=>OfNat.ofNat m)
    (fun _=>Ring.intCast_ofNat m)
  intCast_neg := fun m=>right A (fun _=>((-m:Int):K)) (fun _=> -(m:K)) (fun _=>Ring.intCast_neg m)
  mul_comm := by
    intro a b;refine Quotient.inductionOn₂ a b ?_
    intro x y;exact right A (fun n=>x n*y n) (fun n=>y n*x n) (fun _=>CommSemiring.mul_comm _ _)
  div_eq_mul_inv := by
    intro a b;refine Quotient.inductionOn₂ a b ?_
    intro x y;exact right A (fun n=>x n/y n) (fun n=>x n*(y n)⁻¹) (fun _=>Field.div_eq_mul_inv _ _)
  zero_ne_one := by
    intro eq
    exact A.no (A.more ((agree_iff A (fun _=>(0:K)) (fun _=>1)).mp eq) (fun _ e=>Field.zero_ne_one e))
  inv_zero := right A (fun _=>(0:K)⁻¹) (fun _=>0) (fun _=>Field.inv_zero)
  mul_inv_cancel := by
    intro a;refine Quotient.inductionOn a ?_
    intro x h
    apply (agree_iff A (fun n=>x n*(x n)⁻¹) (fun _=>1)).mpr
    rcases A.side (fun n=>x n=0) with b|b
    · exact (h ((agree_iff _ _ _).mpr b)).elim
    · exact A.more b (fun _ e=>Field.mul_inv_cancel e)
  zpow_zero := by
    intro a;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n^(0:Int)) (fun _=>1) (fun _=>Field.zpow_zero _)
  zpow_succ := by
    intro a m;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n^((m:Int)+1)) (fun n=>x n^(m:Int)*x n) (fun _=>Field.zpow_succ _ _)
  zpow_neg := by
    intro a m;refine Quotient.inductionOn a ?_
    intro x;exact right A (fun n=>x n^(-m)) (fun n=>(x n^m)⁻¹) (fun _=>Field.zpow_neg _ _)


omit [Field K] in
theorem lifted (a : Cloud A K) : ∃x:Nat→K,mk A x=a := by
  induction a using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

def rep (a : Cloud A K) : Nat→K := choose (lifted A a)

omit [Field K] in
theorem rep_eq (a : Cloud A K) : mk A (rep A a)=a := choose_spec (lifted _ _)

omit [Field K] in
theorem diff_iff (x y : Nat→K) : mk A x≠mk A y ↔ A.p (fun n=>x n≠y n) := by
  constructor
  · intro h;exact (A.side _).resolve_left (fun w=>h ((agree_iff A x y).mpr w))
  · intro h q
    exact A.no (A.more (A.both h ((agree_iff A x y).mp q)) (fun _ v=>v.1 v.2))

def embed (x : K) := mk A (fun _=>x)

def Ground (S : K→Prop) (x : Cloud A K) := ∃y,S y ∧ embed A y=x

theorem floor (S : K→Prop) (s : Base S) : Base (Ground A S) := by
  refine ⟨⟨0,s.zero,rfl⟩,⟨1,s.one,rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x-y,s.sub hx hy,rfl⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,s.mul hx hy,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ p
    have nz : x≠0 := fun e=>p (by rw [e];rfl)
    exact ⟨x⁻¹,s.inv hx nz,rfl⟩

end
end Aperture101.Germ
