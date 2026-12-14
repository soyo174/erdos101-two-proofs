import PalmBraid101
namespace Array101.Bend
open Lean.Grind Classical Aperture101 Aperture101.Drift
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1200000

open Aperture101.Germ
open Aperture101.Meridian (tiny tiny_pos tiny_follows compare_steps compare_limit)
variable {K : Type} [Field K] {A : Ultra} {p : Form K} {x y z : K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open Aperture101.Sundial
variable {a b c d e f δ ε : K}


private theorem congrArg₂ {L : Type} (f : L → L → L) {x y z w : L} (h : x=y) (g : z=w) :
    f x z = f y w := by rw [h,g]

structure Film (K : Type) where
  atPt : K → K → K
  speed : K → K → K

def constFilm (r : K) : Film K := ⟨fun _ _ => r,fun _ _ => 0⟩

def film (K : Type) [Field K] : Ops K (Film K) where
  lit := constFilm
  zero := constFilm 0
  one := constFilm 1
  add f g := ⟨fun x y => f.atPt x y + g.atPt x y,fun x y => f.speed x y + g.speed x y⟩
  sub f g := ⟨fun x y => f.atPt x y - g.atPt x y,fun x y => f.speed x y - g.speed x y⟩
  mul f g := ⟨fun x y => f.atPt x y * g.atPt x y,
    fun x y => f.speed x y * g.atPt x y + f.atPt x y * g.speed x y⟩

def Shoots (A : Ultra) (a b : K) (f : Film K) (g : Grid K) : Prop :=
  f.atPt a b=g.o ∧ f.speed a b=g.i ∧
  Grad A (fun t => f.atPt t b) a g.i ∧ Grad A (f.atPt a) b g.j ∧ Grad A (f.speed a) b g.t

variable {m n : Film K} {r s : Grid K}

theorem Shoots.constant : Shoots A a b (constFilm x) (Grid.constant x) :=
  ⟨rfl,rfl,Grad.constants _ _ _,Grad.constants _ _ _,Grad.constants _ _ _⟩

theorem Shoots.add (h : Shoots A a b m r) (g : Shoots A a b n s) :
    Shoots A a b ((film K).add m n) ((jets K).add r s) :=
  ⟨congrArg₂ (·+·) h.1 g.1,congrArg₂ (·+·) h.2.1 g.2.1,h.2.2.1.add g.2.2.1,
    h.2.2.2.1.add g.2.2.2.1,h.2.2.2.2.add g.2.2.2.2⟩

theorem Shoots.sub (h : Shoots A a b m r) (g : Shoots A a b n s) :
    Shoots A a b ((film K).sub m n) ((jets K).sub r s) :=
  ⟨congrArg₂ (·-·) h.1 g.1,congrArg₂ (·-·) h.2.1 g.2.1,h.2.2.1.sub g.2.2.1,
    h.2.2.2.1.sub g.2.2.2.1,h.2.2.2.2.sub g.2.2.2.2⟩

theorem Shoots.mul (h : Shoots A a b m r) (g : Shoots A a b n s) :
    Shoots A a b ((film K).mul m n) ((jets K).mul r s) := by
  obtain ⟨hm,sm,mi,mj,mt⟩ := h
  obtain ⟨hn,sn,ni,nj,nt⟩ := g
  have i := mi.prod ni
  have j := mj.prod nj
  have t := (mt.prod nj).add (mj.prod nt)
  rw [hm,hn] at i j
  rw [hm,hn,sm,sn] at t
  rw [show r.t*s.o+r.i*s.j+(r.j*s.i+r.o*s.t) = r.t*s.o+r.i*s.j+r.j*s.i+r.o*s.t by grind] at t
  exact ⟨congrArg₂ (·*·) hm hn,
    congrArg₂ (·+·) (congrArg₂ (·*·) sm hn) (congrArg₂ (·*·) hm sn),i,j,t⟩

theorem Shoots.sync (A : Ultra) (a b : K) : Sync (film K) (jets K) (Shoots A a b) :=
  ⟨fun _ => .constant,.constant,.constant,Shoots.add,Shoots.sub,Shoots.mul⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem still (a b : K) : Sync (film K) (scalar id) (fun f q => f.atPt a b = q) := by
  constructor <;> simp [film,scalar,constFilm] <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ground : Sync (jets K) (scalar id) (fun f q => f.o = q) := by
  constructor <;> simp [jets,scalar,Grid.constant,Grid.zip] <;> grind

def Ux (K : Type) [Field K] : Film K := ⟨fun x _ => x,fun _ _ => 1⟩
def Uy (K : Type) [Field K] : Film K := ⟨fun _ y => y,fun _ _ => 0⟩
def three (Z S : K → K → K) := vars (Ux K) (Uy K) (Film.mk Z S)

theorem shot {Z S : K → K → K} (x : Grad A (fun t => Z t b) a (S a b))
    (y : Grad A (Z a) b c) (t : Grad A (S a) b d) :
    ∀ i, Shoots A a b (three Z S i)
      (vars (gx a) (gy b) ⟨Z a b,S a b,c,d⟩ i) :=
  onVars (P:=Shoots A a b) (x:=Ux K) (y:=Uy K) (z:=Film.mk Z S)
    (u:=gx a) (v:=gy b) (w:=⟨Z a b,S a b,c,d⟩)
    ⟨rfl,rfl,Grad.identity _ _,Grad.constants _ _ _,Grad.constants _ _ _⟩
    ⟨rfl,rfl,Grad.constants _ _ _,Grad.identity _ _,Grad.constants _ _ _⟩ ⟨rfl,rfl,x,y,t⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Form.still (p : Form K) (Z S : K → K → K) (i : Axis) :
    (p.step (film K) (three Z S) (three Z S) i).atPt = fun x y => p.der i x y (Z x y) := by
  funext x y
  have u (i : Axis) : (three Z S i).atPt x y = vars x y (Z x y) i := by cases i <;> rfl
  exact (Bend.still x y).step p u u i

end
end Array101.Bend
#print axioms Array101.Bend.Shoots.sync
