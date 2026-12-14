import PalmJet101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000


variable {K F : Type} [Field K] [Field F]

def gx (x : K) : Grid K := ⟨x,1,0,0⟩
def gy (y : K) : Grid K := ⟨y,0,1,0⟩
def slope (a c : K) := (0-a)*c⁻¹

def Form.dx (p : Form K) (x y z : K) := slope (p.der .x x y z) (p.der .z x y z)
def Form.dy (p : Form K) (x y z : K) := slope (p.der .y x y z) (p.der .z x y z)

def Form.implicit (p : Form K) (x y z : K) (t : K) : Grid K :=
  ⟨z,p.dx x y z,p.dy x y z,t⟩

def Form.mix (p : Form K) (x y z : K) :=
  slope (p.eval (jets K) (vars (gx x) (gy y) (p.implicit x y z 0))).t (p.der .z x y z)

def Form.surface (p : Form K) (x y z : K) :=
  vars (gx x) (gy y) (p.implicit x y z (p.mix x y z))

def Grid.wedge (g : Grid K) := g.o*g.t - g.i*g.j

def Form.twist (p : Form K) (x y z : K) :=
  let U := p.surface x y z
  let f := p.step (jets K) U U .x
  let g := p.step (jets K) U U .y
  f.wedge * (g.o*g.o) - g.wedge * (f.o*f.o)

def Form.eqn (p : Form K) (ι : K → F) (a c z : F) := p.eval (scalar ι) (vars a c z)

structure Roots (p : Form K) (ι : K → F) (a b c d : F) (Z : Grid F) : Prop where
  o : p.eqn ι a c Z.o = 0
  i : p.eqn ι b c Z.i = 0
  j : p.eqn ι a d Z.j = 0
  t : p.eqn ι b d Z.t = 0

structure Place (R : Residue F K) (a b c d : F) (Z : Grid F) (x y z : K) : Prop where
  ax : R.good a x
  bx : R.good b x
  cy : R.good c y
  dy : R.good d y
  oz : R.good Z.o z
  iz : R.good Z.i z
  jz : R.good Z.j z
  tz : R.good Z.t z

variable {R : Residue F K} {ι : K → F} {u v a b c d : F} {p : Form K} {x y z : K}
  {Z : Grid F}

theorem slant {A C : F} {α γ : K} (f : R.good A α) (g : R.good C γ) (nz : γ ≠ 0) :
    R.good (slope A C) (slope α γ) :=
  R.mul (R.sub R.zero f) (R.inv g nz)

theorem first {A C i : F} (nz : C ≠ 0) (eq : u*A+(i-a)*C = 0) :
    i = a + u*slope A C := by
  unfold slope
  grind

theorem Place.small (e : Place R a b c d Z x y z) :
    R.good (b-a) 0 ∧ R.good (d-c) 0 := by
  have f := R.sub e.bx e.ax
  have g := R.sub e.dy e.cy
  rw [show x-x=0 by grind] at f
  rw [show y-y=0 by grind] at g
  exact ⟨f,g⟩

theorem horizontal (e : R.good a x) (r : b = a+u*1) :
    Tracks R u v (Grid.hor a b) (gx x) :=
  ⟨e,1,0,0,r,by simp only [Grid.hor];grind,by simp only [Grid.hor];grind,R.one,R.zero,R.zero⟩

theorem vertical (e : R.good c y) (r : d = c+v*1) :
    Tracks R u v (Grid.ver c d) (gy y) :=
  ⟨e,0,1,0,by simp only [Grid.ver];grind,r,by simp only [Grid.ver];grind,R.zero,R.one,R.zero⟩

omit [Field K] in
theorem Form.balance (p : Form K) (ι : K → F) (a b c d o i : F) :
    let q := p.step (scalar ι) (vars a c o) (vars b d i)
    p.eqn ι b d i - p.eqn ι a c o = (b-a)*q .x+(d-c)*q .y+(i-o)*q .z :=
  p.cut ι (vars a c o) (vars b d i)

theorem Place.initial (e : Place R a b c d Z x y z) (fix : Fixed R ι)
    (h : Roots p ι a b c d Z) (nz : p.der .z x y z ≠ 0) :
    ∃ I J, Z.i=Z.o+(b-a)*I ∧ Z.j=Z.o+(d-c)*J ∧
      R.good I (p.dx x y z) ∧ R.good J (p.dy x y z) := by
  have ri := fix.der p (onVars e.ax e.cy e.oz) (onVars e.bx e.cy e.iz)
  have rj := fix.der p (onVars e.ax e.cy e.oz) (onVars e.ax e.dy e.jz)
  have hi := p.balance ι a b c c Z.o Z.i
  have hj := p.balance ι a a c d Z.o Z.j
  simp only [h.i,h.o] at hi
  simp only [h.j,h.o] at hj
  refine ⟨_,_,?_,?_,slant (ri .x) (ri .z) nz,slant (rj .y) (rj .z) nz⟩
  · exact first (nonzero (ri .z) nz) (by grind)
  · exact first (nonzero (rj .z) nz) (by grind)

omit [Field K] in
theorem Form.corner (p : Form K) (ι : K → F) (X Y Z : Grid F) (r : Corner) :
    (p.eval (physical ι) (vars X Y Z)).get r =
    p.eqn ι (X.get r) (Y.get r) (Z.get r) := by
  rw [p.valueAt]
  unfold eqn
  congr 1
  funext a
  cases a <;> rfl

theorem Tracks.last {g : Grid F} {r : Grid K} (h : Tracks R u v g r)
    (o : g.o=0) (i : g.i=0) (j : g.j=0) :
    ∃ T, g.t = u*v*T ∧ R.good T r.t := by
  obtain ⟨_,I,J,T,q,w,l,_,_,ht⟩ := h
  exact ⟨T,by grind,ht⟩

theorem Place.solved (e : Place R a b c d Z x y z) (fix : Fixed R ι)
    (h : Roots p ι a b c d Z) (nz : p.der .z x y z ≠ 0) :
    Tracks R (b-a) (d-c) Z (p.implicit x y z (p.mix x y z)) := by
  obtain ⟨I,J,hi,hj,ri,rj⟩ := e.initial fix h nz
  let X := Grid.hor a b
  let Y := Grid.ver c d
  let W : Grid F := ⟨Z.o,Z.i,Z.j,Z.o+(b-a)*I+(d-c)*J⟩
  have tx : Tracks R (b-a) (d-c) X (gx x) := horizontal e.ax (by grind)
  have ty : Tracks R (b-a) (d-c) Y (gy y) := vertical e.cy (by grind)
  have tw : Tracks R (b-a) (d-c) W (p.implicit x y z 0) :=
    ⟨e.oz,I,J,0,hi,hj,by simp only [W];grind,ri,rj,R.zero⟩
  have so := p.corner ι X Y W .o
  have si := p.corner ι X Y W .i
  have sj := p.corner ι X Y W .j
  have st := p.corner ι X Y W .t
  simp only [Grid.get,W,X,Y,Grid.hor,Grid.ver,h.o,h.i,h.j] at so si sj
  have g := (fix.grids e.small.1 e.small.2).eval p (onVars tx ty tw)
  obtain ⟨T,qt,rt⟩ := g.last so si sj
  change (p.eval (physical ι) (vars X Y W)).t = p.eqn ι b d W.t at st
  have w : R.good W.t z := increment (increment e.oz ri e.small.1) rj e.small.2
  have rt' := fix.der p (onVars e.bx e.dy w) (onVars e.bx e.dy e.tz) .z
  have ht := p.balance ι b b d d W.t Z.t
  simp only [h.t,← st,qt] at ht
  refine ⟨e.oz,I,J,_,hi,hj,?_,ri,rj,slant rt rt' nz⟩
  exact first (a:=W.t) (nonzero rt' nz) (by grind)

end
end Array101.Bend
#print axioms Array101.Bend.Place.solved
