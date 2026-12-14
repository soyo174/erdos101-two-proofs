import PalmGrid101
import OrderedMedian101
namespace Array101.Rail
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (charge cleanBox box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

structure Edge (K : Type) where
  l : K × K
  r : K × K
  L : K × K

def ht (L : K×K) (u : K) := L.2-u*L.1

def Edge.atX (e : Edge K) (u : K) := ht e.L u

structure Valid (P : List (K×K)) (e : Edge K) : Prop where
  left : e.l∈P
  right : e.r∈P
  lt : e.l.1<e.r.1
  start : e.atX e.l.1=e.l.2
  stop : e.atX e.r.1=e.r.2
  alone : ∀p∈P, e.l.1<p.1 → p.1<e.r.1 → e.atX p.1≠p.2

def Cross (e f : Edge K) := e.L≠f.L ∧
  ∃s, e.l.1<s ∧ s<e.r.1 ∧ f.l.1<s ∧ s<f.r.1 ∧ e.atX s=f.atX s

def Quiet (E : List (Edge K)) := ∀e∈E,∀f∈E,¬Cross e f
variable {P F : List (K×K)} {E T : List (Edge K)}
  {e f g i : Edge K} {v w : K×K} {u s t : K} {a : Bool}

omit [OrderedRing K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem coincide {e f:Edge K} (p : e.atX u=f.atX u) (q : e.atX s=f.atX s)
    (ne : u≠s) : e.L=f.L := by
  unfold Edge.atX ht at *
  have : (u-s)*(e.L.1-f.L.1)=0 := by grind
  have i : e.L.1=f.L.1 := by grind
  exact Prod.ext i (by grind)

omit [OrderedRing K] in
theorem Cross.apart (c : Cross e f) (p : Valid P e) (q : Valid P f) :
    e.l≠f.l ∧ e.l≠f.r ∧ e.r≠f.l ∧ e.r≠f.r := by
  obtain ⟨h,u,i,j,k,l,z⟩ := c
  have d (s : K) (ne : u≠s) : e.atX s ≠ f.atX s := fun m => h (coincide z m ne)
  have := d e.l.1 (by grind)
  have := d e.r.1 (by grind)
  have := p.start; have := p.stop; have := q.start; have := q.stop
  grind

omit [OrderedRing K] in
theorem Valid.equal (p : Valid P e) (q : Valid P f) (h : e.L=f.L)
    (s : K) (a : e.l.1<s) (b : s≤e.r.1) (i : f.l.1<s) (j : s≤f.r.1) : e=f := by
  have y (u) : e.atX u=f.atX u := by simp only [Edge.atX,h]
  have left : e.l=f.l := by
    have u := p.alone _ q.left
    have v := q.alone _ p.left
    have := q.start
    have := p.start
    apply Prod.ext <;> grind
  have right : e.r=f.r := by
    have u := p.alone _ q.right
    have v := q.alone _ p.right
    have := q.stop
    have := p.stop
    apply Prod.ext <;> grind
  cases e; cases f; simp_all only

omit [OrderedRing K] in
theorem Valid.unique (p : Valid P e) (q : Valid P f)
    (h : e.L=f.L) (l : e.l=f.l) : e=f := by
  by_cases t : e.r.1≤f.r.1
  · exact p.equal q h _ p.lt (Std.le_refl _) (by rw [←l];exact p.lt) t
  exact q.equal p h.symm _ q.lt (Std.le_refl _) (by rw [l];exact q.lt) (by grind) |>.symm

theorem ivt (lt : s<t) (p : e.atX s<f.atX s) (q : f.atX t<e.atX t) :
    ∃u, s<u ∧ u<t ∧ e.atX u=f.atX u := by
  let d := f.L.1-e.L.1
  have a : 0<d := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_nonneg (show 0≤ -d by grind) (show 0≤t-s by grind)
    unfold Edge.atX ht at p q
    unfold d at *
    grind
  let x := (f.L.2-e.L.2)*d⁻¹
  have z : x*d=f.L.2-e.L.2 := by
    have := Field.mul_inv_cancel (by grind : d≠0)
    unfold x;grind
  have l : s<x := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_nonneg (show 0≤s-x by grind) (show 0≤d by grind)
    unfold Edge.atX ht at p
    unfold d at *
    grind
  have r : x<t := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_nonneg (show 0≤x-t by grind) (show 0≤d by grind)
    unfold Edge.atX ht at q
    unfold d at *
    grind
  refine ⟨x,l,r,?_⟩
  unfold Edge.atX ht
  unfold d at *
  grind

theorem no_swap (q : ¬Cross e f)
    (left : e.l.1≤s) (left' : f.l.1≤s)
    (right : t≤e.r.1) (right' : t≤f.r.1)
    (lt : s<t) (p : e.atX s<f.atX s) : e.atX t≤f.atX t := by
  apply Classical.byContradiction; intro h
  obtain ⟨u,a,b,z⟩ := ivt lt p (by grind)
  have ne : e.L≠f.L := by
    intro k
    unfold Edge.atX at p
    grind
  exact q ⟨ne,u,by grind,by grind,by grind,by grind,z⟩

end
end Array101.Rail
#print axioms Array101.Rail.no_swap