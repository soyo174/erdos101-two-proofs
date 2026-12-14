import ApertureTensor101
namespace Aperture101.Trace
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {K V I J A : Type} [Field K]

variable {S : K→Prop} {l r : List K} {x y : K}

/-- Membership in a base-linear span; entries need not be distinct. -/
inductive Span (S : K→Prop) (l : List K) : K→Prop
| zero : Span S l 0
| use {x : K} : x∈l → Span S l x
| sub {x y : K} : Span S l x → Span S l y → Span S l (x-y)
| smul {x c : K} : S c → Span S l x → Span S l (c*x)

def times (l r : List K) : List K := l.flatMap fun x => r.map fun y => x*y

theorem times_size (l r : List K) : (times l r).length=l.length*r.length := by
  unfold times
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.add_mul,Nat.add_comm]

def pow (l : List K) : Nat → List K
| 0 => [1]
| n+1 => times l (pow l n)

theorem pow_size (l : List K) (n : Nat) : (pow l n).length=l.length^n := by
  induction n with
  | zero => simp [pow]
  | succ n h => rw [pow,times_size,h,Nat.pow_succ,Nat.mul_comm]

theorem Span.add (a : Span S l x) (b : Span S l y) : Span S l (x+y) := by
  rw [show x+y=x-(0-y) by grind]
  exact a.sub (.sub .zero b)

theorem Span.prod (a : Span S l x) (b : Span S r y) : Span S (times l r) (x*y) := by
  induction a with
  | zero => rw [Semiring.zero_mul];exact .zero
  | @use u m =>
    induction b with
    | zero => rw [Semiring.mul_zero];exact .zero
    | use k => exact .use (List.mem_flatMap.mpr ⟨u,m,List.mem_map.mpr ⟨_,k,rfl⟩⟩)
    | @sub c d _ _ c' d' =>
      rw [show u*(c-d)=u*c-u*d by grind];exact c'.sub d'
    | @smul d c h _ ih =>
      rw [show u*(c*d)=c*(u*d) by grind];exact ih.smul h
  | @sub c d _ _ c' d' =>
    rw [show (c-d)*y=c*y-d*y by grind];exact c'.sub d'
  | @smul d c h _ ih =>
    rw [show c*d*y=c*(d*y) by grind];exact ih.smul h

theorem Span.shift (a : Span S l x) (y : K) : Span S (l.map (fun z => y*z)) (y*x) := by
  induction a with
  | zero => rw [Semiring.mul_zero];exact .zero
  | use k => exact .use (List.mem_map.mpr ⟨_,k,rfl⟩)
  | @sub u v _ _ hu hv =>
    rw [show y*(u-v)=y*u-y*v by grind];exact hu.sub hv
  | @smul d c h _ ih =>
    rw [show y*(c*d)=c*(y*d) by grind];exact ih.smul h

/-- Bi support in an explicit right span, valid for every base-valued projector. -/
def Basis (S : K→Prop) (l : List K) (X : Bi S) : Prop :=
  ∀ f : Map S, (∀ x, S (f.get x)) → Span S l (X.at' f)

variable {X Y : Bi S}

theorem Basis.zero (S : K→Prop) (l : List K) : Basis S l 0 := by
  intro f _
  rw [Bi.at_zero]
  exact .zero

theorem Basis.one (S : K→Prop) : Basis S [1] 1 := by
  intro f h
  rw [Bi.at_one,←Semiring.mul_one (f.get 1)]
  exact .smul (h _) (.use (by simp))

theorem Basis.sub (a : Basis S l X) (b : Basis S l Y) : Basis S l (X-Y) := by
  intro f h;rw [Bi.at_sub];exact (a f h).sub (b f h)

theorem Basis.left (a : Basis S l X) (c : K) : Basis S l ((Bi.l S).m c*X) := by
  intro f h
  change Span S l ((Bi.left S c*X).at' f)
  rw [Bi.left_mul]
  exact a _ (fun _ => h _)

theorem Basis.atom (S : K→Prop) (h : x∈l) : Basis S l ((Bi.r S).m x) := by
  intro f sf
  change Span S l (x*f.get 1)
  rw [CommSemiring.mul_comm]
  exact .smul (sf _) (.use h)


inductive Pack (S : K→Prop) (l : List K) : Bi S → Prop
| zero : Pack S l 0
| atom {x : K} : x∈l → Pack S l ((Bi.r S).m x)
| sub {X Y : Bi S} : Pack S l X → Pack S l Y → Pack S l (X-Y)
| smul (c : K) {X : Bi S} : Pack S l X → Pack S l ((Bi.l S).m c*X)

theorem Pack.one (S : K→Prop) : Pack S [1] 1 := by
  rw [←(Bi.r S).one];exact .atom (by simp)

theorem Pack.basis (h : Pack S l X) : Basis S l X := by
  induction h with
  | zero => exact .zero _ _
  | atom h => exact .atom _ h
  | sub _ _ x y => exact x.sub y
  | smul _ _ h => exact h.left _

theorem Pack.prod (a : Pack S l X) (b : Pack S r Y) : Pack S (times l r) (X*Y) := by
  induction a with
  | zero => rw [Semiring.zero_mul];exact .zero
  | @atom u m =>
    induction b with
    | zero => rw [Semiring.mul_zero];exact .zero
    | atom k =>
      rw [←(Bi.r S).mul]
      exact .atom (List.mem_flatMap.mpr ⟨u,m,List.mem_map.mpr ⟨_,k,rfl⟩⟩)
    | @sub c d _ _ c' d' =>
      rw [show (Bi.r S).m u*(c-d)=(Bi.r S).m u*c-(Bi.r S).m u*d by grind]
      exact c'.sub d'
    | @smul v d _ h =>
      rw [show (Bi.r S).m u*((Bi.l S).m v*d)=(Bi.l S).m v*((Bi.r S).m u*d) by grind]
      exact h.smul v
  | @sub c d _ _ c' d' =>
    rw [show (c-d)*Y=c*Y-d*Y by grind];exact c'.sub d'
  | @smul c d _ ih =>
    rw [Semiring.mul_assoc];exact ih.smul c

/-- Equalizer of two copies of K on the determinant tensor. -/
def Equal (X : Bi S) (x : K) := (Bi.l S).m x * X = (Bi.r S).m x * X

theorem Equal.base (X : Bi S) (h : S x) : Equal X x :=
  congrArg (fun t => t*X) (Bi.cross x h)

theorem Equal.sub (a : Equal X x) (b : Equal X y) : Equal X (x-y) := by
  unfold Equal at *
  rw [(Bi.l S).sub,(Bi.r S).sub];grind

theorem Equal.mul (a : Equal X x) (b : Equal X y) : Equal X (x*y) := by
  unfold Equal at *
  rw [(Bi.l S).mul,(Bi.r S).mul,Semiring.mul_assoc,b,
    CommSemiring.mul_comm ((Bi.r S).m y),← Semiring.mul_assoc,
    a,Semiring.mul_assoc,CommSemiring.mul_comm X,Semiring.mul_assoc]

theorem Equal.inv (a : Equal X x) (ne : x ≠ 0) : Equal X x⁻¹ := by
  have L : (Bi.l S).m x⁻¹ * (Bi.l S).m x = 1 := by
    rw [←(Bi.l S).mul,show x⁻¹*x=1 by grind,(Bi.l S).one]
  have R : (Bi.r S).m x⁻¹ * (Bi.r S).m x = 1 := by
    rw [←(Bi.r S).mul,show x⁻¹*x=1 by grind,(Bi.r S).one]
  unfold Equal at *
  calc
    _ = (Bi.l S).m x⁻¹ * ((Bi.r S).m x⁻¹ * ((Bi.r S).m x * X)) := by
      rw [←Semiring.mul_assoc ((Bi.r S).m x⁻¹),R,Semiring.one_mul]
    _ = _ := by rw [←a];grind

theorem Equal.field (X : Bi S) (B : Base S) : Base (Equal X) :=
  ⟨Equal.base X B.zero,Equal.base X B.one,fun a b => a.sub b,
    fun a b => a.mul b,fun a n => a.inv n⟩

/-- The nonzero determinant tensor yields an explicit finite spanning list
for every component of the equalizer field, including all rational functions
of the input coordinates. -/
theorem Pack.finite (B : Base S) (h : Pack S l X) (d : Bi.diag X ≠ 0) :
    ∃ a : List K, a.length=l.length ∧ ∀ x, Equal X x → Span S a x := by
  obtain ⟨f,bf,f0⟩ := X.lawful.projected B ⟨Map.id S,d⟩
  refine ⟨l.map (fun z => (X.at' f)⁻¹*z),List.length_map _,?_⟩
  intro x eq
  have expr : X.at' (f.pull x) = x*(X.at' f) := by
    rw [←Bi.left_mul,←Bi.right_mul]
    exact congrArg (fun t => Bi.at' t f) eq
  have v := (h.basis (f.pull x) (fun _ => bf _)).shift (X.at' f)⁻¹
  rwa [expr,show (X.at' f)⁻¹*(x*X.at' f)=x by grind] at v

end
end Aperture101.Trace
