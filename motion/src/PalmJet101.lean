import PalmForm101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

/-- Slots are 00,10,01,11 on the sampling side and base, first, second,
mixed derivative on the residue side. -/
structure Grid (K : Type) where
  o : K
  i : K
  j : K
  t : K

inductive Corner | o | i | j | t

variable {K F : Type}

def Grid.get (g : Grid K) : Corner → K
  | .o => g.o
  | .i => g.i
  | .j => g.j
  | .t => g.t

def Grid.c (x : K) : Grid K := ⟨x,x,x,x⟩
def Grid.hor (x y : K) : Grid K := ⟨x,y,x,y⟩
def Grid.ver (x y : K) : Grid K := ⟨x,x,y,y⟩
def Grid.zip (f : K → K → K) (x y : Grid K) : Grid K :=
  ⟨f x.o y.o,f x.i y.i,f x.j y.j,f x.t y.t⟩

variable [Field F]

def physical (ι : K → F) : Ops K (Grid F) where
  lit a := Grid.c (ι a)
  zero := Grid.c 0
  one := Grid.c 1
  add := Grid.zip (·+·)
  sub := Grid.zip (·-·)
  mul := Grid.zip (·*·)

def Grid.constant (x : F) : Grid F := ⟨x,0,0,0⟩

def jets (K : Type) [Field K] : Ops K (Grid K) where
  lit := Grid.constant
  zero := Grid.constant 0
  one := Grid.constant 1
  add := Grid.zip (·+·)
  sub := Grid.zip (·-·)
  mul f g := ⟨f.o*g.o,f.i*g.o+f.o*g.i,f.j*g.o+f.o*g.j,
    f.t*g.o+f.i*g.j+f.j*g.i+f.o*g.t⟩

theorem physical.sync (ι : K → F) (r : Corner) :
    Sync (physical ι) (scalar ι) (fun g a => g.get r = a) := by
  cases r <;> constructor <;> simp [physical,scalar,Grid.get,Grid.zip,Grid.c] <;> grind

theorem Form.valueAt (p : Form K) (ι : K → F) (g : Axis → Grid F) (r : Corner) :
    (p.eval (physical ι) g).get r = p.eval (scalar ι) (fun i => (g i).get r) :=
  (physical.sync ι r).eval p (fun _ => rfl)

theorem Form.stepAt (p : Form K) (ι : K → F) (g h : Axis → Grid F) (i : Axis) (r : Corner) :
    (p.step (physical ι) g h i).get r =
      p.step (scalar ι) (fun i => (g i).get r) (fun i => (h i).get r) i :=
  (physical.sync ι r).step p (fun _ => rfl) (fun _ => rfl) i

variable [Field K] {R : Residue F K} {ι : K → F} {u v : F}

def Tracks (R : Residue F K) (u v : F) (x : Grid F) (a : Grid K) : Prop :=
  R.good x.o a.o ∧ ∃ i j t : F, x.i = x.o + u*i ∧ x.j = x.o + v*j ∧
    x.t = x.o + u*i + v*j + u*v*t ∧ R.good i a.i ∧ R.good j a.j ∧ R.good t a.t

variable {f g : Grid F} {a b : Grid K}

theorem lift_const {x : F} {c : K} (p : R.good x c) :
    Tracks R u v (Grid.c x) (Grid.constant c) :=
  ⟨p,0,0,0,by simp only [Grid.c];grind,by simp only [Grid.c];grind,
    by simp only [Grid.c];grind,R.zero,R.zero,R.zero⟩

theorem Tracks.sum (x : Tracks R u v f a) (y : Tracks R u v g b) :
    Tracks R u v (Grid.zip (·+·) f g) (Grid.zip (·+·) a b) := by
  obtain ⟨fo,i,j,t,xi,xj,xt,ri,rj,rt⟩ := x
  obtain ⟨go,k,l,w,yk,yl,yw,rk,rl,rw⟩ := y
  exact ⟨Residue.add fo go,i+k,j+l,t+w,by simp [Grid.zip];grind,by simp [Grid.zip];grind,
    by simp [Grid.zip];grind,Residue.add ri rk,Residue.add rj rl,Residue.add rt rw⟩

theorem Tracks.sub (x : Tracks R u v f a) (y : Tracks R u v g b) :
    Tracks R u v (Grid.zip (·-·) f g) (Grid.zip (·-·) a b) := by
  obtain ⟨fo,i,j,t,xi,xj,xt,ri,rj,rt⟩ := x
  obtain ⟨go,k,l,w,yk,yl,yw,rk,rl,rw⟩ := y
  exact ⟨R.sub fo go,i-k,j-l,t-w,by simp [Grid.zip];grind,by simp [Grid.zip];grind,
    by simp [Grid.zip];grind,R.sub ri rk,R.sub rj rl,R.sub rt rw⟩

theorem increment {x y : F} {c d : K} (a : R.good x c) (b : R.good y d)
    (hu : R.good u 0) : R.good (x+u*y) c := by
  have h := Residue.add a (R.mul hu b)
  rwa [Semiring.zero_mul,Semiring.add_zero] at h

theorem Tracks.prod (hu : R.good u 0) (hv : R.good v 0)
    (x : Tracks R u v f a) (y : Tracks R u v g b) :
    Tracks R u v (Grid.zip (·*·) f g) ((jets K).mul a b) := by
  obtain ⟨fo,i,j,t,xi,xj,xt,ri,rj,rt⟩ := x
  obtain ⟨go,k,l,w,yk,yl,yw,rk,rl,rw⟩ := y
  have fii : R.good f.i a.o := xi.symm ▸ increment fo ri hu
  have fjj : R.good f.j a.o := xj.symm ▸ increment fo rj hv
  have ftt : R.good f.t a.o := by
    rw [xt]
    exact increment (increment (increment fo ri hu) rj hv) rt
      (by have := R.mul hu hv; rwa [Semiring.zero_mul] at this)
  refine ⟨R.mul fo go,i*g.o + f.i*k,j*g.o+f.j*l,
    t*g.o+(i+v*t)*l+(j+u*t)*k+f.t*w,?_,?_,?_,Residue.add (R.mul ri go) (R.mul fii rk),
    Residue.add (R.mul rj go) (R.mul fjj rl),
    Residue.add (Residue.add (Residue.add (R.mul rt go) (R.mul (increment ri rt hv) rl))
      (R.mul (increment rj rt hu) rk)) (R.mul ftt rw)⟩ <;>
    simp only [Grid.zip,xi,xj,xt,yk,yl,yw] <;> grind

theorem Fixed.grids (base : Fixed R ι) (hu : R.good u 0) (hv : R.good v 0) :
    Sync (physical ι) (jets K) (Tracks R u v) :=
  ⟨fun x => lift_const (base x),lift_const R.zero,lift_const R.one,
    Tracks.sum,Tracks.sub,Tracks.prod hu hv⟩

end
end Array101.Bend
#print axioms Array101.Bend.Fixed.grids
