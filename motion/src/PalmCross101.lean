import PalmFilm101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {p : Form K} {x y z a b c d : K}

def flow (x y z a b c : K) := vars (gx x) (gy y) (Grid.mk z a b c)

def Form.move (p : Form K) (x y z a b c : K) :=
  p.eval (jets K) (flow x y z a b c)

def Form.piece (p : Form K) (x y z a b c : K) (i : Axis) :=
  p.step (jets K) (flow x y z a b c) (flow x y z a b c) i

theorem Form.base (p : Form K) (x y z a b c : K) (i : Axis) :
    (p.piece x y z a b c i).o = p.der i x y z := by
  have h (j : Axis) : (flow x y z a b c j).o = vars x y z j := by cases j <;> rfl
  exact ground.step p h h i

theorem Form.leaf (p : Form K) (x y z a b c : K) :
    (p.move x y z a b c).o = p.at3 x y z := by
  have h (j : Axis) : (flow x y z a b c j).o = vars x y z j := by cases j <;> rfl
  exact ground.eval p h

theorem Form.film_shift (p : Form K) (Z S : K → K → K) (i : Axis) (x y b c : K) :
    (p.step (film K) (three Z S) (three Z S) i).speed x y =
    (p.piece x y (Z x y) (S x y) b c i).i := by
  have h : Sync (film K) (jets K) (fun f g => f.atPt x y=g.o ∧ f.speed x y=g.i) := by
    constructor <;> simp [film,jets,Grid.constant,Grid.zip,constFilm] <;> grind
  have e (j : Axis) : (three Z S j).atPt x y =
      (flow x y (Z x y) (S x y) b c j).o ∧
      (three Z S j).speed x y = (flow x y (Z x y) (S x y) b c j).i := by
    cases j <;> exact ⟨rfl,rfl⟩
  exact (h.step p e e i).2

theorem Form.axis_stable (p : Form K) (x y z a b c d : K) (i : Axis) :
    (p.piece x y z a b c i).j=(p.piece x y z a b d i).j := by
  have h : Sync (jets K) (jets K) (fun f g => f.o=g.o ∧ f.j=g.j) := by
    constructor <;> simp [jets,Grid.constant,Grid.zip] <;> grind
  have e (j : Axis) : (flow x y z a b c j).o = (flow x y z a b d j).o ∧
      (flow x y z a b c j).j = (flow x y z a b d j).j := by
    cases j <;> exact ⟨rfl,rfl⟩
  exact (h.step p e e i).2

theorem Form.components (p : Form K) (x y z a b c : K) :
    let w := p.move x y z a b c
    let r := p.piece x y z a b c .x
    let t := p.piece x y z a b c .z
    w.i=r.o+a*t.o ∧ w.t=r.j+a*t.j+c*t.o := by
  unfold move piece
  induction p with
  | lit k => simp only [eval,step,jets,Grid.constant];grind
  | var i => cases i <;> simp [eval,step,jets,Grid.constant,flow,gx,gy,vars] <;> grind
  | sub f g h k | mul f g h k =>
    rw [eval,step,step]
    simp only [show (jets K).add = Grid.zip (·+·) from rfl,
      show (jets K).sub = Grid.zip (·-·) from rfl,
      show (jets K).mul = fun f g => ⟨f.o*g.o,f.i*g.o+f.o*g.i,f.j*g.o+f.o*g.j,
        f.t*g.o+f.i*g.j+f.j*g.i+f.o*g.t⟩ from rfl,Grid.zip]
    grind

def Form.wait (p : Form K) (Z : K → K → K) (x y : K) := p.dx x y (Z x y)

def Form.turn (p : Form K) (x y z : K) (i : Axis) :=
  p.piece x y z (p.dx x y z) (p.dy x y z) (p.mix x y z) i

theorem Form.turn_base (p : Form K) (x y z : K) (i : Axis) :
    (p.turn x y z i).o=p.der i x y z := p.base _ _ _ _ _ _ _

theorem Form.blend (p : Form K) (x y z : K) :
    p.mix x y z = slope ((p.turn x y z .x).j + p.dx x y z * (p.turn x y z .z).j)
      (p.der .z x y z) := by
  have q := (p.components x y z (p.dx x y z) (p.dy x y z) 0).2
  rw [show ∀ t s : K, t+0*s=t by intros;grind,
    p.axis_stable x y z _ _ 0 (p.mix x y z),p.axis_stable x y z _ _ 0 (p.mix x y z)] at q
  exact congrArg (fun t => slope t (p.der .z x y z)) q

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

open Aperture101.Sundial Aperture101.Germ
variable {A : Ultra} {Z : K → K → K}

theorem Form.spec (p : Form K) (x y : K) (Z : K → K → K)
    (hy : Grad A (Z x) y (p.dy x y (Z x y))) (i : Axis) :
    Grad A (fun t => p.der i x t (Z x t)) y (p.turn x y (Z x y) i).j := by
  have h : Sync (film K) (jets K) (fun a b => a.atPt x y=b.o ∧ Grad A (a.atPt x) y b.j) := by
    constructor
    · intro k;exact ⟨rfl,Grad.constants _ _ _⟩
    · exact ⟨rfl,Grad.constants _ _ _⟩
    · exact ⟨rfl,Grad.constants _ _ _⟩
    · intro m n r s h k
      exact ⟨by change m.atPt x y+n.atPt x y=r.o+s.o;rw [h.1,k.1],h.2.add k.2⟩
    · intro m n r s h k
      exact ⟨by change m.atPt x y-n.atPt x y=r.o-s.o;rw [h.1,k.1],h.2.sub k.2⟩
    intro m n r s h k
    have w := h.2.prod k.2
    rw [h.1,k.1] at w
    exact ⟨by change m.atPt x y*n.atPt x y=r.o*s.o;rw [h.1,k.1],w⟩
  have q (j : Axis) : (three Z (p.wait Z) j).atPt x y=(p.surface x y (Z x y) j).o ∧
      Grad A ((three Z (p.wait Z) j).atPt x) y (p.surface x y (Z x y) j).j := by
    cases j
    · exact ⟨rfl,Grad.constants _ _ _⟩
    · exact ⟨rfl,Grad.identity _ _⟩
    · exact ⟨rfl,hy⟩
  have w := (h.step p q q i).2
  rw [p.still] at w
  exact w

theorem Form.weight (p : Form K) (x y : K) (Z : K → K → K)
    (hy : Grad A (Z x) y (p.dy x y (Z x y))) (hz : p.der .z x y (Z x y)≠0) :
    Grad A (p.wait Z x) y (p.mix x y (Z x y)) := by
  have w := ((Grad.constants A y 0).sub (p.spec x y Z hy .x)).prod
    ((p.spec x y Z hy .z).inv hz)
  rw [p.blend]
  unfold dx slope
  exact Eq.mp (congrArg (Grad A (p.wait Z x) y) (show
    (0-(p.turn x y (Z x y) .x).j)*(p.der .z x y (Z x y))⁻¹ +
    (0-p.der .x x y (Z x y))*((0-(p.turn x y (Z x y) .z).j)*
      (p.der .z x y (Z x y))⁻¹*(p.der .z x y (Z x y))⁻¹) =
    (0-((p.turn x y (Z x y) .x).j+(0-p.der .x x y (Z x y))*(p.der .z x y (Z x y))⁻¹*
       (p.turn x y (Z x y) .z).j))*(p.der .z x y (Z x y))⁻¹ by grind)) w

end
end Array101.Bend
#print axioms Array101.Bend.Form.weight
