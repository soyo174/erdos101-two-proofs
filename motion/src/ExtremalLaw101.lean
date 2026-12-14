import ExtremalJet101
import ExtremalPeak101
namespace Array101.Law
open Lean.Grind Classical Aperture101 Aperture101.Variation
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

variable {f g : K → K} {e l : K}

def pert (x y : V → K) (z : K) (i : V) := x i * (1+z*y i)
def W (r : Row V E) (x : V → K) (e : E) := four r x e ^ 6
def add4 (r : Row V E) (y : V → K) (e : E) :=
   y (r.A e) + y (r.B e) + y (r.C e) + y (r.D e)
def sqr (y : V → K) (i : V) := y i ^ 2
def row (r : Row V E) (t : List E) (x : V → K) (u : E → K) :=
   tot t (fun e => W r x e * u e)
def budget (s : List V) (x y : V → K) := tot s (fun i => x i ^ 16 * y i)

def J6 (f : K → K) (a b c : K) := Jet f a (6*a*b) (a*(18*b^2-3*c))

theorem J6.mul (p : J6 f a b c) (q : J6 g d e l) : J6 (fun z => f z * g z) (a*d) (b+e) (c+l) :=
  (Jet.mul p q).convert (by intro; rfl) rfl (by grind) (by grind)

theorem step6 (a b : K) : J6 (fun z => (a*(1+z*b))^6) (a^6) b (b^2) :=
  (jetStep a (a*b)).cube.sq.convert (by intro; grind) (by grind) (by grind) (by grind)

theorem step16 (a b : K) : Jet (fun z => (a*(1+z*b))^16)
      (a^16) (16*(a^16*b)) (120*(a^16*b^2)) :=
  (jetStep a (a*b)).sq.sq.sq.sq.convert (by intro; grind) (by grind) (by grind) (by grind)

theorem stepFour (r : Row V E) (x y : V → K) (e : E) :
    J6 (fun z => W r (pert x y z) e) (W r x e) (add4 r y e) (add4 r (sqr y) e) := by
  let m := fun i => step6 (x i) (y i)
  have k := (((m (r.A e)).mul (m (r.B e))).mul (m (r.C e))).mul (m (r.D e))
  unfold W four pert
  simp only [mulPow]
  simp only [mulPow] at k; exact k

theorem stepMass (s : List V) (x y : V → K) :
    Jet (fun z => mass s (pert x y z)) (mass s x) (16 * budget s x y)
     (120 * budget s x (sqr y)) := by
  unfold budget
  rw [←distribute,←distribute]
  exact jetSum (F:=fun z i => pert x y z i ^ 16) (fun i _ => step16 (x i) (y i))

theorem stepScore (r : Row V E) (t : List E) (x y : V → K) :
    Jet (fun z => score r t (pert x y z)) (score r t x)
      (6 * row r t x (add4 r y))
      (18 * row r t x (sqr (add4 r y)) - 3 * row r t x (add4 r (sqr y))) := by
  unfold row
  rw [←distribute,←distribute,←distribute,←minus]
  refine jetSum (F:=fun z => W r (pert x y z)) ?_
  intro i _
  have k := stepFour r x y i
  exact Jet.convert k (by intro; rfl) rfl (by grind) (by unfold sqr; grind)

theorem multJet (p : Jet f a b c) (k : K) :
    Jet (fun z => f z * k) (a*k) (b*k) (c*k) :=
  (p.mul (jetConst k)).convert (by intro; rfl) rfl (by grind) (by grind)

theorem Peak.marginal (h : Peak r s t x) (y : V → K) :
    mass s x * row r t x (add4 r y) = 4 * score r t x * budget s x y := by
  have p := multJet (stepScore r t x y).sq (mass s x ^ 3)
  have q := multJet (stepMass s x y).cube (score r t x ^ 2)
  rw [show mass s x ^ 3 * score r t x ^ 2 = score r t x ^ 2 * mass s x ^ 3 by grind] at q
  have e := (p.min q (fun z => by
    rw [show mass s (pert x y z) ^ 3 * score r t x ^ 2 = score r t x ^ 2 * mass s (pert x y z)^3 by grind]
    exact h.cmp (pert x y z))).1
  have a := h.hp
  have b := h.bp
  have k : 12 * score r t x * mass s x ^ 2 ≠ 0 :=
    by
      have := OrderedRing.mul_pos (OrderedRing.mul_pos (show (0:K)<12 by grind) b) (ppos a 2)
      grind
  grind


theorem quadratic (H B S U V J L : K) (p : 0 < H)
    (m : H*S=4*B*J) (v : H*V=4*B*L)
    (h : (2*B*(18*U-3*V)+(6*S)^2)*H^3 ≤
      (3*H^2*(120*L)+3*H*(16*J)^2)*B^2) :
    3*B*U ≤ 8*B*V + S^2 := by
  have eq : (3*H^2*(120*L)+3*H*(16*J)^2)*B^2 =
      90*H^2*B*(4*B*L)+48*H*(4*B*J)^2 := by grind
  rw [eq,←v,←m] at h
  apply mulDrop (OrderedRing.mul_pos (show (0:K)<12 by grind) (ppos p 3))
  grind

theorem Peak.variation (h : Peak r s t x) (y : V → K) :
    3 * score r t x * row r t x (sqr (add4 r y)) ≤
    8 * score r t x * row r t x (add4 r (sqr y)) + row r t x (add4 r y) ^ 2 := by
  have p := multJet (stepScore r t x y).sq (mass s x ^ 3)
  have q := multJet (stepMass s x y).cube (score r t x ^ 2)
  rw [show mass s x ^ 3 * score r t x ^ 2 = score r t x ^ 2 * mass s x ^ 3 by grind] at q
  have e := (p.min q (fun z => by
    rw [show mass s (pert x y z) ^ 3 * score r t x ^ 2 = score r t x ^ 2 * mass s (pert x y z)^3 by grind]
    exact h.cmp (pert x y z))).2
  exact quadratic _ _ _ _ _ _ _ h.hp (h.marginal y) (h.marginal (sqr y)) e

#print axioms Peak.marginal
#print axioms Peak.variation

end
end Array101.Law
