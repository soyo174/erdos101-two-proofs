import ApertureStandard101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

inductive Axis | x | y | z
  deriving DecidableEq

inductive Form (K : Type) where
  | lit : K → Form K
  | var : Axis → Form K
  | sub : Form K → Form K → Form K
  | mul : Form K → Form K → Form K

structure Ops (K A : Type) where
  lit : K → A
  zero : A
  one : A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A

variable {K A B F : Type}

def vars (a b c : A) : Axis → A
  | .x => a
  | .y => b
  | .z => c

def scalar [Field F] (ι : K → F) : Ops K F where
  lit := ι
  zero := 0
  one := 1
  add := (·+·)
  sub := (·-·)
  mul := (·*·)

def Form.eval (p : Form K) (E : Ops K A) (a : Axis → A) : A :=
  match p with
  | .lit x => E.lit x
  | .var i => a i
  | .sub f g => E.sub (f.eval E a) (g.eval E a)
  | .mul f g => E.mul (f.eval E a) (g.eval E a)

def Form.at3 [Field K] (p : Form K) (x y z : K) : K := p.eval (scalar id) (vars x y z)

/-- Simultaneous three-coordinate secant coefficients: no division by the
displacement is taken, so this works just as well at coincident endpoints. -/
def Form.step (p : Form K) (E : Ops K A) (a b : Axis → A) (i : Axis) : A :=
  match p with
  | .lit _ => E.zero
  | .var j => if i = j then E.one else E.zero
  | .sub f g => E.sub (f.step E a b i) (g.step E a b i)
  | .mul f g => E.add (E.mul (f.step E a b i) (g.eval E a))
      (E.mul (f.eval E b) (g.step E a b i))

def Form.der [Field K] (p : Form K) (i : Axis) (x y z : K) :=
  p.step (scalar id) (vars x y z) (vars x y z) i

structure Sync (E : Ops K A) (F : Ops K B) (P : A → B → Prop) : Prop where
  lit : ∀ k, P (E.lit k) (F.lit k)
  zero : P E.zero F.zero
  one : P E.one F.one
  add : ∀ {x y u v}, P x u → P y v → P (E.add x y) (F.add u v)
  sub : ∀ {x y u v}, P x u → P y v → P (E.sub x y) (F.sub u v)
  mul : ∀ {x y u v}, P x u → P y v → P (E.mul x y) (F.mul u v)

variable {D : Ops K A} {E : Ops K B} {P : A → B → Prop}
  {a b : Axis → A} {u v : Axis → B}

theorem Sync.eval (h : Sync D E P) (p : Form K) (f : ∀ i, P (a i) (u i)) :
    P (p.eval D a) (p.eval E u) := by
  induction p with
  | lit x => exact h.lit x
  | var i => exact f i
  | sub _ _ i j => exact h.sub i j
  | mul _ _ i j => exact h.mul i j

theorem Sync.step (h : Sync D E P) (p : Form K)
    (f : ∀ i, P (a i) (u i)) (g : ∀ i, P (b i) (v i)) (i : Axis) :
    P (p.step D a b i) (p.step E u v i) := by
  induction p with
  | lit x => exact h.zero
  | var j =>
    by_cases z : i=j
    · simp only [Form.step,if_pos z];exact h.one
    simp only [Form.step,if_neg z];exact h.zero
  | sub _ _ i j => exact h.sub i j
  | mul x y i j => exact h.add (h.mul i (h.eval y f)) (h.mul (h.eval x g) j)

theorem onVars {x y z : A} {u v w : B} (f : P x u) (g : P y v) (h : P z w) :
    ∀ i, P (vars x y z i) (vars u v w i) := by
  intro i;cases i
  · exact f
  · exact g
  · exact h

variable [Field F]

theorem Form.cut (p : Form K) (ι : K → F) (a b : Axis → F) :
    p.eval (scalar ι) b - p.eval (scalar ι) a =
    (b .x-a .x)*p.step (scalar ι) a b .x +
    (b .y-a .y)*p.step (scalar ι) a b .y +
    (b .z-a .z)*p.step (scalar ι) a b .z := by
  induction p with
  | lit x => simp only [eval,step,scalar];grind
  | var i => cases i <;> simp [eval,step,scalar] <;> grind
  | sub f g u v =>
    rw [eval,eval,step,step,step]
    change (f.eval (scalar ι) b - g.eval (scalar ι) b) -
      (f.eval (scalar ι) a - g.eval (scalar ι) a) = _
    simp only [show (scalar ι).sub = fun x y => x-y from rfl]
    grind
  | mul f g u v =>
    have c := congrArg (fun t => t*g.eval (scalar ι) a) u
    have d := congrArg (fun t => f.eval (scalar ι) b*t) v
    rw [eval,eval,step,step,step]
    simp only [show (scalar ι).mul = fun x y => x*y from rfl,
      show (scalar ι).add = fun x y => x+y from rfl]
    grind

variable [Field K] {R : Residue F K} {ι : K → F}

def Fixed (R : Residue F K) (ι : K → F) := ∀ x, R.good (ι x) x

theorem Fixed.sync (h : Fixed R ι) :
    Sync (scalar ι) (scalar id) R.good :=
  ⟨h,R.zero,R.one,Residue.add,R.sub,R.mul⟩

theorem Fixed.der (h : Fixed R ι) (p : Form K) {x y z : K} {a b : Axis → F}
    (ha : ∀ i, R.good (a i) (vars x y z i)) (hb : ∀ i, R.good (b i) (vars x y z i))
    (i : Axis) : R.good (p.step (scalar ι) a b i) (p.der i x y z) :=
  h.sync.step p ha hb i

theorem nonzero {u : F} {x : K} (h : R.good u x) (p : x ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact p (R.uni h R.zero)

end
end Array101.Bend
#print axioms Array101.Bend.Form.cut
