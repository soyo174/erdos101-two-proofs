import PalmFilm101
import ApertureDefined101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Sundial
variable {K : Type} [Field K] {p : Form K} {S : K → Prop} {D : K → K → K → Prop}
  {f g : K → K → K → K} {u v : K → K → K → Grid K}

def Express (S : K → Prop) (D : K → K → K → Prop) (f : K → K → K → K) :=
  ∃ n d : Form K, Defined S n ∧ Defined S d ∧
    ∀x y z, D x y z → d.at3 x y z ≠ 0 ∧ n.at3 x y z = f x y z * d.at3 x y z

theorem Express.mul (i : Express S D f) (j : Express S D g) :
    Express S D (fun x y z => f x y z * g x y z) := by
  obtain ⟨M,B,m,b,q⟩ := i
  obtain ⟨N,C,n,c,w⟩ := j
  refine ⟨.mul M N,.mul B C,⟨m,n⟩,⟨b,c⟩,?_⟩
  intro x y z e
  obtain ⟨bn,me⟩ := q x y z e
  obtain ⟨cn,ne⟩ := w x y z e
  change B.at3 x y z * C.at3 x y z ≠ 0 ∧
    M.at3 x y z * N.at3 x y z = _ * (B.at3 x y z * C.at3 x y z)
  grind

theorem Express.sub (i : Express S D f) (j : Express S D g) :
    Express S D (fun x y z => f x y z - g x y z) := by
  obtain ⟨M,B,m,b,q⟩ := i
  obtain ⟨N,C,n,c,w⟩ := j
  refine ⟨.sub (.mul M C) (.mul N B),.mul B C,⟨⟨m,c⟩,⟨n,b⟩⟩,⟨b,c⟩,?_⟩
  intro x y z e
  obtain ⟨bn,me⟩ := q x y z e
  obtain ⟨cn,ne⟩ := w x y z e
  change B.at3 x y z * C.at3 x y z ≠ 0 ∧
    M.at3 x y z * C.at3 x y z - N.at3 x y z * B.at3 x y z =
    _ * (B.at3 x y z * C.at3 x y z)
  grind

theorem Express.inv (i : Express S D f) (nz : ∀x y z, D x y z → f x y z≠0) :
    Express S D (fun x y z => (f x y z)⁻¹) := by
  obtain ⟨M,B,m,b,q⟩ := i
  refine ⟨B,M,b,m,?_⟩
  intro x y z e
  obtain ⟨bn,me⟩ := q x y z e
  have := nz x y z e
  grind

theorem Express.literal (s : S 1) {a : K} (h : S a) : Express S D (fun _ _ _ => a) :=
  ⟨.lit a,.lit 1,h,s,fun _ _ _ _ => ⟨show (1:K) ≠ 0 by grind, show a = a*1 by grind⟩⟩

theorem Express.axis (s : S 1) (i : Axis) : Express S D (fun x y z => vars x y z i) :=
  ⟨.var i,.lit 1,trivial,s,fun x y z _ => ⟨show (1:K) ≠ 0 by grind,
    show vars x y z i = vars x y z i*1 by grind⟩⟩

theorem Express.add (i : Express S D f) (j : Express S D g) :
    Express S D (fun x y z => f x y z + g x y z) := by
  have h := i.sub ((j.sub j).sub j)
  rw [show (fun x y z => f x y z - (g x y z-g x y z-g x y z)) =
    (fun x y z => f x y z + g x y z) by funext x y z;grind] at h
  exact h

structure Fraction (S : K → Prop) (D : K → K → K → Prop) (u : K → K → K → Grid K) : Prop where
  o : Express S D (fun x y z => (u x y z).o)
  i : Express S D (fun x y z => (u x y z).i)
  j : Express S D (fun x y z => (u x y z).j)
  t : Express S D (fun x y z => (u x y z).t)

theorem Fraction.mul (a : Fraction S D u) (b : Fraction S D v) :
    Fraction S D (fun x y z => (jets K).mul (u x y z) (v x y z)) :=
  ⟨a.o.mul b.o,(a.i.mul b.o).add (a.o.mul b.i),(a.j.mul b.o).add (a.o.mul b.j),
    (((a.t.mul b.o).add (a.i.mul b.j)).add (a.j.mul b.i)).add (a.o.mul b.t)⟩

theorem Fraction.add (a : Fraction S D u) (b : Fraction S D v) :
    Fraction S D (fun x y z => (jets K).add (u x y z) (v x y z)) :=
  ⟨a.o.add b.o,a.i.add b.i,a.j.add b.j,a.t.add b.t⟩

theorem Fraction.sub (a : Fraction S D u) (b : Fraction S D v) :
    Fraction S D (fun x y z => (jets K).sub (u x y z) (v x y z)) :=
  ⟨a.o.sub b.o,a.i.sub b.i,a.j.sub b.j,a.t.sub b.t⟩

theorem Fraction.wedge (a : Fraction S D u) :
    Express S D (fun x y z => (u x y z).wedge) :=
  (a.o.mul a.t).sub (a.i.mul a.j)

variable {W : K → K → K → Axis → Grid K} (s₀ : S 0) (s₁ : S 1)
include s₀ s₁

theorem Fraction.const {a : K} (h : S a) : Fraction S D (fun _ _ _ => Grid.constant a) :=
  ⟨Express.literal s₁ h,Express.literal s₁ s₀,Express.literal s₁ s₀,Express.literal s₁ s₀⟩

theorem Fraction.eval (h : Defined S p) (b : ∀i, Fraction S D (fun x y z => W x y z i)) :
    Fraction S D (fun x y z => p.eval (jets K) (W x y z)) := by
  induction p with
  | lit c => exact const s₀ s₁ (a:=c) h
  | var i => exact b i
  | sub r s u v => exact (u h.1).sub (v h.2)
  | mul r s u v => exact (u h.1).mul (v h.2)

theorem Fraction.step (h : Defined S p) (b : ∀i, Fraction S D (fun x y z => W x y z i)) (i : Axis) :
    Fraction S D (fun x y z => p.step (jets K) (W x y z) (W x y z) i) := by
  induction p with
  | lit c => exact const s₀ s₁ s₀
  | var j =>
    by_cases e : i=j
    · simp only [Form.step,if_pos e];exact const s₀ s₁ s₁
    simp only [Form.step,if_neg e];exact const s₀ s₁ s₀
  | sub r s u v => exact (u h.1).sub (v h.2)
  | mul r s u v => exact ((u h.1).mul (eval s₀ s₁ h.2 b)).add ((eval s₀ s₁ h.1 b).mul (v h.2))

theorem Fraction.vars {W : K → K → K → Grid K} (h : Fraction S D W) :
    ∀ i, Fraction S D (fun x y z => Bend.vars (gx x) (gy y) (W x y z) i) := by
  intro i
  have q := Express.literal (D:=D) s₁ s₀
  have r := Express.literal (D:=D) s₁ s₁
  cases i
  · exact ⟨Express.axis s₁ .x,r,q,q⟩
  · exact ⟨Express.axis s₁ .y,q,r,q⟩
  · exact h

theorem Express.der (h : Defined S p) (i : Axis) : Express S D (p.der i) := by
  have q := Express.literal (D:=D) s₁ s₀
  let U (x y z : K) := vars (gx x) (gy y) (Grid.constant z)
  have b : ∀ i, Fraction S D (fun x y z => U x y z i) :=
    Fraction.vars s₀ s₁ (W:=fun _ _ z => Grid.constant z) ⟨Express.axis s₁ .z,q,q,q⟩
  have g := (Fraction.step s₀ s₁ h b i).o
  have ei : (fun x y z => (p.step (jets K) (U x y z) (U x y z) i).o) = p.der i := by
    funext x y z
    have v (j : Axis) : (U x y z j).o = vars x y z j := by cases j <;> rfl
    exact ground.step p v v i
  rwa [ei] at g

def Form.zone (p : Form K) := fun x y z => p.der .z x y z ≠ 0

theorem Express.tilt (h : Defined S p) (v : Express S p.zone f) :
    Express S p.zone (fun x y z => slope (f x y z) (p.der .z x y z)) :=
  ((literal s₁ s₀).sub v).mul ((der s₀ s₁ h .z).inv (fun _ _ _ u => u))

theorem Fraction.implicit (h : Defined S p) (v : Express S p.zone f) :
    Fraction S p.zone (fun x y z => p.implicit x y z (f x y z)) :=
  ⟨Express.axis s₁ .z,Express.tilt s₀ s₁ h (Express.der s₀ s₁ h .x),
    Express.tilt s₀ s₁ h (Express.der s₀ s₁ h .y),v⟩

theorem Express.twist (h : Defined S p) : Express S p.zone p.twist := by
  have k := Fraction.implicit s₀ s₁ h (Express.literal s₁ s₀)
  have m : Express S p.zone p.mix := Express.tilt s₀ s₁ h
    (Fraction.eval s₀ s₁ h (Fraction.vars s₀ s₁ k)).t
  have w := Fraction.vars s₀ s₁ (Fraction.implicit s₀ s₁ h m)
  have a := Fraction.step s₀ s₁ h w .x
  have b := Fraction.step s₀ s₁ h w .y
  exact (a.wedge.mul (b.o.mul b.o)).sub (b.wedge.mul (a.o.mul a.o))

theorem Form.numerator (h : Defined S p) :
    ∃ q : Form K, Defined S q ∧ ∀x y z, p.der .z x y z ≠ 0 →
      (q.at3 x y z=0 ↔ p.twist x y z=0) := by
  obtain ⟨q,t,w,_,b⟩ := Express.twist s₀ s₁ h
  refine ⟨q,w,?_⟩
  intro x y z nz
  obtain ⟨ne,eq⟩ := b x y z nz
  grind

end
end Array101.Bend
#print axioms Array101.Bend.Form.numerator
