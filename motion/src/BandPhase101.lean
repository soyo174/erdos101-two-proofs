import Std
namespace Array101.Band
open Lean.Grind Classical
noncomputable section
variable {K : Type} [Field K]

/-- Signed nonzero field elements, written as an additive group.
No logarithms, analytic continuity or order on K are used. -/
structure Phase (K : Type) [Field K] where
  val : K
  nz : val≠0

namespace Phase
theorem ext {x y : Phase K} (e : x.val=y.val) : x=y := by
  cases x; cases y; simp_all

def id : Phase K := ⟨1,by grind⟩
def join (x y : Phase K) : Phase K := ⟨x.val*y.val,by have:=x.nz;have:=y.nz;grind⟩
def opp (x : Phase K) : Phase K := ⟨x.val⁻¹,by have:=x.nz;grind⟩
def pow (x : Phase K) : Nat → Phase K
  | 0 => id
  | n+1 => join (pow x n) x

def act (x : Phase K) : Int → Phase K
  | .ofNat n => pow x n
  | .negSucc n => pow (opp x) (n+1)

theorem shift (x : Phase K) (n : Int) :
    (act x (n+1)).val=(act x n).val*x.val := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    have e := Field.inv_mul_cancel x.nz
    have y (n : Nat) : (pow (opp x) (n+1)).val = (pow (opp x) n).val*x.val⁻¹ := rfl
    rw [act,y]
    cases n with
    | zero =>
      change (1:K)=1*x.val⁻¹*x.val
      grind
    | succ n =>
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega,act]
      grind

theorem combine (x : Phase K) (n m : Int) :
    (act x (n+m)).val=(act x n).val*(act x m).val := by
  have a : (act x 0).val=1 := rfl
  have zn := x.nz
  have b (i : Int) :
      (act x (i+m)).val=(act x i).val*(act x m).val ↔
      (act x (i+1+m)).val=(act x (i+1)).val*(act x m).val := by
    rw [show i+1+m=i+m+1 by omega,shift,shift]
    constructor
    · intro e;grind
    intro e
    have eq : ((act x (i+m)).val-(act x i).val*(act x m).val)*x.val=0 := by grind
    grind
  have z : (act x (0+m)).val=(act x 0).val*(act x m).val := by rw [a,Int.zero_add];grind
  cases n with
  | ofNat n =>
    induction n with
    | zero => exact z
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n+1 by rfl]
      exact (b _).mp ih
  | negSucc n =>
    induction n with
    | zero => apply (b _).mpr; rw [show Int.negSucc 0+1 = 0 by omega]; exact z
    | succ n ih =>
      apply (b _).mpr
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      exact ih

instance : IntModule (Phase K) where
  zero := id
  add := join
  neg := opp
  sub x y := join x (opp y)
  zsmul := ⟨fun i x => act x i⟩
  nsmul := ⟨fun i x => pow x i⟩
  add_zero x := ext (show x.val*1=x.val by grind)
  add_comm x y := ext (show x.val*y.val=y.val*x.val by grind)
  add_assoc x y z := ext (show x.val*y.val*z.val=x.val*(y.val*z.val) by grind)
  neg_add_cancel x := ext (Field.inv_mul_cancel x.nz)
  sub_eq_add_neg _ _ := rfl
  zero_zsmul _ := rfl
  one_zsmul x := ext (show 1*x.val=x.val by grind)
  add_zsmul n m x := ext (combine x n m)
  zsmul_natCast_eq_nsmul _ _ := rfl

def pin (x : K) : Phase K := if h : x≠0 then ⟨x,h⟩ else 0
theorem unpin {x : K} (h : x≠0) : (pin x).val=x := by simp [pin,h]
theorem val_join (x y : Phase K) : (x+y).val=x.val*y.val := rfl
end Phase
end
end Array101.Band
#print axioms Array101.Band.Phase.combine