import PalmImplicit101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000


variable {K F : Type} [Field K] [Field F] {R : Residue F K} {ι : K → F}
  {a b c d e f g h u v : F} {p : Form K} {x y z : K} {Z : Grid F}

theorem Tracks.hor {i : Grid F} {j : Grid K} (s : Tracks R u v i j) (hu : R.good u 0) :
    R.good i.i j.o := by
  obtain ⟨r,_,_,_,hi,_,_,ri,_⟩ := s
  rw [hi];exact increment r ri hu

theorem Tracks.ver {i : Grid F} {j : Grid K} (s : Tracks R u v i j) (hv : R.good v 0) :
    R.good i.j j.o := by
  obtain ⟨r,_,_,_,_,hj,_,_,rj,_⟩ := s
  rw [hj];exact increment r rj hv

theorem Tracks.det {i : Grid F} {j : Grid K} (s : Tracks R u v i j) :
    ∃ t, i.wedge = u*v*t ∧ R.good t j.wedge := by
  obtain ⟨r,I,J,T,hi,hj,ht,ri,rj,rt⟩ := s
  exact ⟨i.o*T-I*J,by unfold Grid.wedge;grind,R.sub (R.mul r rt) (R.mul ri rj)⟩

theorem det_equal {r s : Grid F} {i j : Grid K}
    (hu : R.good u 0) (hv : R.good v 0) (nu : u≠0) (nv : v≠0)
    (h₁ : Tracks R u v r i) (h₂ : Tracks R u v s j)
    (eq : r.o*r.t*s.i*s.j = r.i*r.j*s.o*s.t) :
    i.wedge*(j.o*j.o)-j.wedge*(i.o*i.o) = 0 := by
  obtain ⟨m,hm,rm⟩ := h₁.det
  obtain ⟨n,hn,rn⟩ := h₂.det
  have p : r.wedge*(s.i*s.j)=s.wedge*(r.i*r.j) := by unfold Grid.wedge;grind
  rw [hm,hn] at p
  have q : m*(s.i*s.j) = n*(r.i*r.j) := by grind
  have w := R.mul rm (R.mul (h₂.hor hu) (h₂.ver hv))
  rw [q] at w
  have z := R.uni w (R.mul rn (R.mul (h₁.hor hu) (h₁.ver hv)))
  grind

theorem primed {u v : F} {q : K} (hq : q≠0) (r : R.good u q)
    (s : R.good v q) (b : a*u=c*v) :
    ∃ w, c=a*w ∧ R.good w 1 := by
  have hv := nonzero s hq
  have h := R.mul r (R.inv s hq)
  rw [show q*q⁻¹=1 by grind] at h
  exact ⟨_,by grind,h⟩

theorem slope_ne (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : slope a b ≠ 0 := by
  unfold slope;grind

theorem Place.trackPairs (left : Place R a b c d Z x y z) (right : Place R e f g h Z x y z)
    (fix : Fixed R ι) (l : Roots p ι a b c d Z) (r : Roots p ι e f g h Z)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0) :
    ∀ i, Tracks R (b-a) (d-c) (vars (Grid.hor e f) (Grid.ver g h) Z i) (p.surface x y z i) := by
  obtain ⟨I,J,hi,hj,ri,rj⟩ := left.initial fix l hz
  obtain ⟨S,T,ks,kt,rs,rt⟩ := right.initial fix r hz
  obtain ⟨m,hm,rm⟩ := primed (slope_ne _ _ hx hz) ri rs
    (a:=b-a) (c:=f-e) (by grind)
  obtain ⟨n,hn,rn⟩ := primed (slope_ne _ _ hy hz) rj rt
    (a:=d-c) (c:=h-g) (by grind)
  have tx : Tracks R (b-a) (d-c) (Grid.hor e f) (gx x) :=
    ⟨right.ax,m,0,0,by simp only [Grid.hor];grind,by simp only [Grid.hor];grind,
      by simp only [Grid.hor];grind,rm,R.zero,R.zero⟩
  have ty : Tracks R (b-a) (d-c) (Grid.ver g h) (gy y) :=
    ⟨right.cy,0,n,0,by simp only [Grid.ver];grind,by simp only [Grid.ver];grind,
      by simp only [Grid.ver];grind,R.zero,rn,R.zero⟩
  exact onVars tx ty (left.solved fix l hz)

omit [Field K] in
theorem Roots.value (l : Roots p ι a b c d Z) (q : Corner) :
    p.eval (scalar ι) (fun i => (vars (Grid.hor a b) (Grid.ver c d) Z i).get q) = 0 := by
  rw [← p.valueAt,p.corner]
  cases q
  · exact l.o
  · exact l.i
  · exact l.j
  · exact l.t

omit [Field K] in
theorem paired {U V : Axis → Grid F} (q : Corner)
    (x : p.eval (scalar ι) (fun i => (U i).get q) = 0)
    (y : p.eval (scalar ι) (fun i => (V i).get q) = 0)
    (same : (V .z).get q = (U .z).get q) :
    ((V .x).get q - (U .x).get q) * (p.step (physical ι) U V .x).get q +
    ((V .y).get q - (U .y).get q) * (p.step (physical ι) U V .y).get q = 0 := by
  have t := p.cut ι (fun i => (U i).get q) (fun i => (V i).get q)
  rw [x,y,same] at t
  rw [p.stepAt,p.stepAt]
  grind

omit [Field K] in
theorem cancel_square (A B : Grid F) (nb : b≠0)
    (o : a*A.o+c*B.o=0) (i : b*A.i+c*B.i=0)
    (j : a*A.j+d*B.j=0) (t : b*A.t+d*B.t=0) :
    A.o*A.t*B.i*B.j = A.i*A.j*B.o*B.t := by
  have q : a*(A.o*B.i) = b*(A.i*B.o) := by grind
  have w : a*(A.j*B.t) = b*(A.t*B.j) := by grind
  have l := congrArg (fun x => x*(A.t*B.j)) q
  have r := congrArg (fun x => x*(A.i*B.o)) w
  grind

theorem octagon (left : Place R a b c d Z x y z) (right : Place R e f g h Z x y z)
    (fix : Fixed R ι) (l : Roots p ι a b c d Z) (r : Roots p ι e f g h Z)
    (hx : p.der .x x y z ≠ 0) (hy : p.der .y x y z ≠ 0) (hz : p.der .z x y z ≠ 0)
    (na : a ≠ b) (nc : c ≠ d) (nf : b ≠ f) :
    p.twist x y z = 0 := by
  let U := vars (Grid.hor a b) (Grid.ver c d) Z
  let V := vars (Grid.hor e f) (Grid.ver g h) Z
  have L := left.trackPairs left fix l l hx hy hz
  have M := left.trackPairs right fix l r hx hy hz
  have s := (fix.grids left.small.1 left.small.2).step p L M
  have w (q : Corner) := paired (U:=U) (V:=V) q (l.value q) (r.value q) rfl
  exact det_equal left.small.1 left.small.2 (by grind) (by grind) (s .x) (s .y)
    (cancel_square _ _ (a:=e-a) (b:=f-b) (c:=g-c) (d:=h-d) (by grind)
      (w .o) (w .i) (w .j) (w .t))

end
end Array101.Bend
#print axioms Array101.Bend.octagon
