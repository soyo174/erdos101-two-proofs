import ApertureTower101
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

variable {S : K→Prop} {p q : Map S→K}

theorem SumForm.add (h : SumForm S p) (k : SumForm S q) : SumForm S (fun f => p f+q f) := by
  induction h with
  | zero => simpa only [show ∀ z:K, 0+z=z by intros;grind] using k
  | @term p v c _ ih =>
    simp only [Semiring.add_assoc]
    exact ih.term v c

theorem SumForm.scale (h : SumForm S p) (a : K) : SumForm S (fun f => a*p f) := by
  induction h with
  | zero => simp only [Semiring.mul_zero];exact .zero
  | @term p v c _ ih =>
    simp only [Semiring.left_distrib,←Semiring.mul_assoc]
    exact ih.term (a*v) c

theorem SumForm.pull (h : SumForm S p) (c : K) : SumForm S (fun f => p (f.pull c)) := by
  induction h with
  | zero => exact .zero
  | term v d _ ih => exact ih.term v (c*d)

structure Bi (S : K→Prop) where
  at' : Map S → K
  lawful : SumForm S at'

namespace Bi
variable {X Y Z : Bi S}

theorem ext (h : ∀ f, X.at' f=Y.at' f) : X=Y := by
  cases X;cases Y;congr;exact funext h

def push (X : Bi S) (f : Map S) : Map S where
  get c := X.at' (f.pull c)
  sub x y := by
    rw [show f.pull (x-y)=(f.pull x).diff (f.pull y) by
      apply Map.ext;intro t
      change f.get ((x-y)*t)=f.get (x*t)-f.get (y*t)
      rw [show (x-y)*t=x*t-y*t by grind,f.sub]]
    exact X.lawful.diff _ _
  mul := by
    intro x sx y
    rw [show f.pull (x*y)=Map.times x (f.pull y) by
      apply Map.ext;intro t
      change f.get (x*y*t)=x*f.get (y*t)
      rw [Semiring.mul_assoc,f.mul sx]]
    exact X.lawful.times _ _

def left (S : K→Prop) (a : K) : Bi S := ⟨fun f => f.get a,by
  have h : SumForm S _ := SumForm.term 1 a (SumForm.zero (S:=S))
  simpa only [Semiring.one_mul,Semiring.add_zero] using h⟩

def right (S : K→Prop) (a : K) : Bi S := ⟨fun f => a*f.get 1,(left S 1).lawful.scale _⟩

def plus (X Y : Bi S) : Bi S := ⟨fun f => X.at' f + Y.at' f,X.lawful.add Y.lawful⟩

def scalar (a : K) (X : Bi S) : Bi S := ⟨fun f => a*X.at' f, X.lawful.scale a⟩

theorem prod_ok (h : SumForm S p) (Y : Bi S) : SumForm S (fun f => p (Y.push f)) := by
  induction h with
  | zero => exact .zero
  | term v c _ ih => exact ((Y.lawful.pull c).scale v).add ih

def prod (X Y : Bi S) : Bi S := ⟨fun f => X.at' (Y.push f),prod_ok X.lawful Y⟩

instance : Mul (Bi S) := ⟨prod⟩
instance : Add (Bi S) := ⟨plus⟩
instance : Neg (Bi S) := ⟨scalar (-1)⟩
instance : Sub (Bi S) := ⟨fun a b => a + -b⟩
instance : NatCast (Bi S) := ⟨fun n => right S (n:K)⟩
instance (n : Nat) : OfNat (Bi S) n := ⟨NatCast.natCast n⟩
instance : IntCast (Bi S) := ⟨fun n => right S (n:K)⟩
instance : SMul Nat (Bi S) := ⟨fun n a => right S (n:K)*a⟩
instance : SMul Int (Bi S) := ⟨fun n a => right S (n:K)*a⟩
def power (X : Bi S) : Nat → Bi S
| 0 => 1
| n+1 => power X n * X
instance : HPow (Bi S) Nat (Bi S) := ⟨power⟩

theorem push_pull (X : Bi S) (f : Map S) (c : K) :
    (X.push f).pull c = X.push (f.pull c) := by
  apply Map.ext;intro d
  change X.at' (f.pull (c*d)) = X.at' ((f.pull c).pull d)
  congr 1
  apply Map.ext;intro i
  change f.get (c*d*i)=f.get (c*(d*i))
  rw [Semiring.mul_assoc]

theorem push_prod (X Y : Bi S) (f : Map S) :
    (X*Y).push f = X.push (Y.push f) := by
  apply Map.ext;intro c
  change X.at' (Y.push (f.pull c)) = X.at' ((Y.push f).pull c)
  rw [push_pull]

theorem push_left (S : K→Prop) (c : K) (f : Map S) : (left S c).push f=f.pull c := by
  apply Map.ext;intro d
  change f.get (d*c)=f.get (c*d)
  rw [CommSemiring.mul_comm]

theorem push_right (S : K→Prop) (c : K) (f : Map S) :
    (right S c).push f=Map.times c f := by
  apply Map.ext;intro d
  change c*f.get (d*1)=c*f.get d
  rw [Semiring.mul_one]

theorem commute (X Y : Bi S) (f : Map S) : (X*Y).at' f=(Y*X).at' f := by
  let box (x : Map S→K) (h : SumForm S x) := Bi.mk x h
  have aux (p : Map S→K) (h : SumForm S p) :
      p (Y.push f)=Y.at' ((box p h).push f) := by
    induction h with
    | zero =>
      have eq : (box _ .zero).push f=f.diff f := by
        apply Map.ext; intro i
        change 0=f.get i-f.get i;grind
      rw [eq,Y.lawful.diff];grind
    | @term p v c h ih =>
      let t := (box p h).push f
      have e : (box _ (SumForm.term v c h)).push f = t.diff (Map.times (-v) (f.pull c)) := by
        apply Map.ext; intro i
        change v*f.get (i*c)+p (f.pull i)=p (f.pull i)- -v*f.get (c*i)
        rw [CommSemiring.mul_comm];grind
      simp only
      rw [e,Y.lawful.diff,Y.lawful.times,ih]
      change v*Y.at' (f.pull c)+Y.at' t=_
      grind
  exact aux X.at' X.lawful

end Bi


namespace Bi

theorem at_mul (X Y : Bi S) (f : Map S) : (X*Y).at' f=X.at' (Y.push f) := rfl
theorem at_add (X Y : Bi S) (f : Map S) : (X+Y).at' f=X.at' f+Y.at' f := rfl
theorem at_neg (X : Bi S) (f : Map S) : (-X).at' f= -X.at' f := by
  change (-1)*X.at' f= -X.at' f;grind

theorem at_right (c : K) (f : Map S) : (right S c).at' f=c*f.get 1 := rfl
theorem at_left (c : K) (f : Map S) : (left S c).at' f=f.get c := rfl

theorem at_one (f : Map S) : (1:Bi S).at' f = f.get 1 := by
  change ((1:Nat):K)*f.get 1=f.get 1;grind
theorem at_zero (f : Map S) : (0:Bi S).at' f = 0 := by
  change ((0:Nat):K)*f.get 1=0;grind

theorem mf (X Y : Bi S) : X*Y=Y*X := ext (commute X Y)

theorem ldis (X Y Z : Bi S) : (X+Y)*Z=X*Z+Y*Z := by
  apply ext;intro f;rfl

theorem om (X : Bi S) : 1*X=X := by
  apply ext;intro f;rw [at_mul,at_one]
  change X.at' (f.pull 1)=X.at' f
  rw [show f.pull 1=f by apply Map.ext;intro i;change f.get (1*i)=_;rw [Semiring.one_mul]]

theorem zm (X : Bi S) : 0*X=0 := by
  apply ext;intro f;rw [at_mul,at_zero,at_zero]

theorem at_zsmul (i : Int) (X : Bi S) (f : Map S) :
    (i • X).at' f=(i:K)*X.at' f := by
  change (right S (i:K)*X).at' f=_
  rw [at_mul,at_right,←at_one,←at_mul,om]

instance : CommRing (Bi S) where
  add_zero X := by apply ext;intro f;rw [at_add,at_zero];grind
  add_comm X Y := by apply ext;intro f;rw [at_add,at_add];grind
  add_assoc X Y Z := by apply ext;intro f;simp only [at_add];grind
  mul_assoc X Y Z := by apply ext;intro f;simp only [at_mul,push_prod]
  mul_comm := mf
  mul_one X := by rw [mf,om]
  one_mul := om
  left_distrib X Y Z := by rw [mf X,ldis,mf Y,mf Z]
  right_distrib := ldis
  zero_mul := zm
  mul_zero X := by rw [mf,zm]
  pow_zero := by intro X;rfl
  pow_succ := by intros;rfl
  ofNat_succ n := by
    apply ext;intro f
    change (right S ((n+1:Nat):K)).at' f=(right S (n:K)+1).at' f
    rw [at_add,at_one,at_right,at_right];grind
  neg_add_cancel X := by apply ext;intro f;rw [at_add,at_neg,at_zero];grind
  sub_eq_add_neg X Y := by rfl
  neg_zsmul i X := by apply ext;intro f;rw [at_zsmul,at_neg,at_zsmul];grind
  zsmul_natCast_eq_nsmul n X := by
    change right S ((n:Int):K)*X=right S (n:K)*X
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    change right S ((n:Int):K)=right S (n:K)
    rw [Ring.intCast_natCast]
  intCast_neg n := by
    apply ext;intro f
    change (right S ((-n:Int):K)).at' f=(-right S (n:K)).at' f
    rw [at_neg,at_right,at_right];grind

end Bi


namespace Bi
variable {X Y : Bi S}

theorem at_sub (X Y : Bi S) (f : Map S) :
    (X-Y).at' f=X.at' f-Y.at' f := by rw [Ring.sub_eq_add_neg,at_add,at_neg];grind

theorem cross (x : K) (h : S x) : left S x=right S x := by
  apply ext;intro f;rw [at_left,at_right,← f.mul h,Semiring.mul_one]

theorem left_mul (x : K) (X : Bi S) (f : Map S) :
    (left S x * X).at' f=X.at' (f.pull x) := rfl

theorem right_mul (x : K) (X : Bi S) (f : Map S) :
    (right S x * X).at' f=x*X.at' f := by rw [at_mul,at_right,←at_one,←at_mul,om]

def diag (X : Bi S) := X.at' (Map.id S)

theorem prod_diag (X Y : Bi S) : diag (X*Y) = diag X * diag Y := by
  have e : Y.push (Map.id S)=Map.times (diag Y) (Map.id S) := by
    apply Map.ext;intro z
    change Y.at' ((Map.id S).pull z)=diag Y*z
    rw [show (Map.id S).pull z=Map.times z (Map.id S) by apply Map.ext;intro i;rfl,
      Y.lawful.times,CommSemiring.mul_comm];rfl
  unfold diag;rw [at_mul,e,X.lawful.times,CommSemiring.mul_comm];rfl

end Bi

structure Morph (K R : Type) [CommRing K] [CommRing R] where
  m : K → R
  zero : m 0=0
  one : m 1=1
  add : ∀ x y, m (x+y)=m x+m y
  sub : ∀ x y, m (x-y)=m x-m y
  mul : ∀ x y, m (x*y)=m x*m y

namespace Bi
def l (S : K→Prop) : Morph K (Bi S) where
  m := left S
  zero := by apply ext;intro f;rw [at_left,at_zero,f.zero]
  one := by apply ext;intro f;rw [at_left,at_one]
  add x y := by apply ext;intro f;rw [at_add,at_left,at_left,at_left,f.add]
  sub x y := by apply ext;intro f;rw [at_sub,at_left,at_left,at_left,f.sub]
  mul x y := by apply ext;intro f;rw [left_mul,at_left,at_left];rfl
def r (S : K→Prop) : Morph K (Bi S) where
  m := right S
  zero := by apply ext;intro f;rw [at_right,at_zero];grind
  one := by apply ext;intro f;rw [at_right,at_one];grind
  add x y := by apply ext;intro f;rw [at_add,at_right,at_right,at_right];grind
  sub x y := by apply ext;intro f;rw [at_sub,at_right,at_right,at_right];grind
  mul x y := by apply ext;intro f;rw [right_mul,at_right,at_right];grind
def diagonal (S : K→Prop) : Morph (Bi S) K where
  m := diag
  zero := at_zero _
  one := at_one _
  add _ _ := rfl
  sub _ _ := at_sub _ _ _
  mul := prod_diag

theorem dl (x : K) : (diagonal S).m ((l S).m x)=x := rfl
theorem dr (x : K) : (diagonal S).m ((r S).m x)=x := by
  change x*1=x;grind
end Bi

end
end Aperture101.Trace
