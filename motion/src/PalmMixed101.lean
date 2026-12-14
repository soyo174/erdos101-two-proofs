import PalmCross101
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

variable {η : K} {Y Z : K → K → K} {r s : Grid K} {g h : Film K}

def Film.logSlope (g : Film K) (a b : K) := g.speed a b * (g.atPt a b)⁻¹
def Film.quotient (g h : Film K) (a b : K) := g.atPt a b * (h.atPt a b)⁻¹
def Film.curve (g h : Film K) (a b : K) :=
  g.quotient h a b * (g.logSlope a b - h.logSlope a b)

theorem Shoots.slope (e : Shoots A a b g r) (n : g.atPt a b ≠ 0) :
    Grad A (g.logSlope a) b (r.wedge*r.o⁻¹*r.o⁻¹) := by
  obtain ⟨v,w,_,j,t⟩ := e
  have k := t.prod (j.inv n)
  rw [v,w] at k
  have q : r.o ≠ 0 := by rw [← v];exact n
  rw [show r.t*r.o⁻¹+r.i*((0-r.j)*r.o⁻¹*r.o⁻¹) = r.wedge*r.o⁻¹*r.o⁻¹
      by unfold Grid.wedge;grind] at k
  exact k

theorem Shoots.rate (e : Shoots A a b g r) (d : Shoots A a b h s)
    (n : g.atPt a b ≠ 0) (m : h.atPt a b ≠ 0) :
    Grad A (fun x => g.quotient h x b) a (g.curve h a b) := by
  have i := e.2.2.1.prod (d.2.2.1.inv m)
  unfold Film.curve Film.quotient Film.logSlope
  have u := e.2.1
  have v := d.2.1
  rw [show g.atPt a b * (h.atPt a b)⁻¹ *
      (g.speed a b * (g.atPt a b)⁻¹ - h.speed a b * (h.atPt a b)⁻¹) =
      r.i * (h.atPt a b)⁻¹ + g.atPt a b*((0-s.i)*(h.atPt a b)⁻¹*(h.atPt a b)⁻¹) by grind]
  exact i

theorem zero_gap (g h : Grid K) (l : g.o≠0) (r : h.o≠0)
    (k : g.wedge*(h.o*h.o) - h.wedge*(g.o*g.o)=0) :
    g.wedge*g.o⁻¹*g.o⁻¹ - h.wedge*h.o⁻¹*h.o⁻¹ = 0 := by
  have e := congrArg (fun t => t*g.o⁻¹*g.o⁻¹*h.o⁻¹*h.o⁻¹) k
  grind

theorem flat_log {f l : K → K} (df : Grad A f b c) (dl : Grad A l b 0) (n : f b≠0) :
    Grad A (fun t => (f t*l t)*(f t)⁻¹) b 0 := by
  have h := (df.prod dl).prod (df.inv n)
  rw [show (c*l b+f b*0)*(f b)⁻¹+f b*l b*((0-c)*(f b)⁻¹*(f b)⁻¹)=0 by grind] at h
  exact h

theorem Shoots.result (e : Shoots A a b g r) (d : Shoots A a b h s)
    (n : g.atPt a b ≠ 0) (m : h.atPt a b ≠ 0)
    (flat : r.wedge*(s.o*s.o) - s.wedge*(r.o*r.o)=0) :
    g.quotient h a b ≠ 0 ∧
    Grad A (fun x => g.quotient h x b) a (g.curve h a b) ∧
    Grad A (fun t => g.curve h a t * (g.quotient h a t)⁻¹) b 0 ∧
    Regular A (g.quotient h a) b := by
  have x := (e.slope n).sub (d.slope m)
  have t := e.2.2.2.1.prod (d.2.2.2.1.inv m)
  have z := zero_gap _ _ (e.1 ▸ n) (d.1 ▸ m) flat
  rw [z] at x
  have non : g.quotient h a b ≠ 0 := by unfold Film.quotient;grind
  exact ⟨non,e.rate d n m,flat_log t x non,t.regular⟩

def Form.scene (p : Form K) (Z : K → K → K) (i : Axis) : Film K :=
  p.step (film K) (three Z (p.wait Z)) (three Z (p.wait Z)) i

def Form.change (p : Form K) (Z : K → K → K) := (p.scene Z .x).curve (p.scene Z .y)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Form.clock (p : Form K) (Z : K → K → K) :
    (p.scene Z .x).quotient (p.scene Z .y) = p.ratio Z := by
  unfold Film.quotient Form.scene
  rw [p.still,p.still]
  rfl

theorem Braid.roll (h : Braid p x y z δ ε η Y Z) (cp : Supremum K)
    (aa : Inside x ε a) (bb : Inside y ε b) (i : Axis) :
    Shoots A a b (p.scene Z i) (p.turn a b (Z a b) i) := by
  have v := shot (A:=A) (S:=p.wait Z) (h.dx cp aa bb) (h.dy cp aa bb)
    (p.weight a b Z (h.dy cp aa bb) (h.rr aa bb .z))
  exact (Shoots.sync A a b).step p v v i

theorem Braid.plane (h : Braid p x y z δ ε η Y Z) (cp : Supremum K)
    (zero : ∀u v w, Box δ (u-x) → Box δ (v-y) → Box δ (w-z) →
      p.at3 u v w=0 → p.twist u v w=0) :
    Plane A p (x-η) (x+η) (y-ε) (y+ε) (z-η) (z+η) (p.ratio Z) (p.change Z) Y := by
  refine ⟨?_,?_,fun _ _ _ => h.single,fun _ _ _ => h.unique⟩
  · intro u v i j
    have a := Inside.extend i h.ne
    have r := h.roll (A:=A) cp a j .x
    have s := h.roll (A:=A) cp a j .y
    have nz (i : Axis) : (p.scene Z i).atPt u v ≠ 0 := by
      unfold Form.scene
      rw [p.still]
      exact h.rr a j i
    obtain ⟨k,e⟩ := h.along _ _ a j
    have f := r.result s (nz .x) (nz .y) (zero _ _ _ (a.tube.widen h.ed)
      ((Inside.tube j).widen h.ed) k.tube e)
    rw [p.clock] at f
    exact f
  intro u w i k
  obtain ⟨a,b⟩ := h.across _ _ i k
  exact ⟨a,b,h.level cp i k⟩

end
end Array101.Bend
#print axioms Array101.Bend.Braid.plane
