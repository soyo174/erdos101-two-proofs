import ExtremalLaw101
namespace Array101.Law
open Lean.Grind Classical Aperture101 Aperture101.Variation
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

variable {g f : E → K}

def loss (r : Row V E) (g : E → K) (y : V → K) (e : E) :=
  add4 r (fun i => (g e - y i)^2) e

theorem sqW (r : Row V E) (x : V → K) (e : E) : 0 ≤ W r x e := by
  have : 0 ≤ (four r x e ^ 3)^2 := OrderedRing.sq_nonneg
  unfold W; grind

theorem rowMono (h : ∀ e ∈ t, f e ≤ g e) :
    row r t x f ≤ row r t x g := mono fun e he =>
  OrderedRing.mul_le_mul_of_nonneg_left (h e he) (sqW _ _ _)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rowAdd (r : Row V E) (t : List E) (x : V → K) (f g : E → K) :
    row r t x (fun e => f e + g e) = row r t x f + row r t x g := by
  unfold row
  rw [←plus]
  exact same fun i _ => by grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rowSub (r : Row V E) (t : List E) (x : V → K) (f g : E → K) :
    row r t x (fun e => f e - g e) = row r t x f - row r t x g := by
  unfold row
  rw [←minus]
  exact same fun i _ => by grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rowConst (r : Row V E) (t : List E) (x : V → K) (c : K) :
    row r t x (fun _ => c) = c * score r t x := by
  unfold row score
  rw [←distribute]
  exact same fun i _ => by unfold W; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rowScale (r : Row V E) (t : List E) (x : V → K) (c : K) (f : E → K) :
    row r t x (fun e => c * f e) = c * row r t x f := by
  unfold row
  rw [←distribute]
  exact same fun i _ => by grind

theorem squares (B S : K) (g : E → K) (y : V → K) :
    0 ≤ 8*B^2*(3*row r t x (loss r g y)-4*row r t x (sqr g)) +
       9*B^2*row r t x (sqr (add4 r y)) - 24*B^2*row r t x (add4 r (sqr y)) +
       48*B*S*row r t x g - 18*B*S*row r t x (add4 r y) + 9*S^2 * score r t x := by
  rw [←rowConst,←rowScale r t x (18*B*S),←rowScale r t x (48*B*S),
      ←rowScale r t x (24*B^2),←rowScale r t x (9*B^2),
      ←rowScale r t x 4, ←rowScale r t x 3, ←rowSub, ←rowScale]
  repeat first | rw [←rowAdd] | rw [←rowSub]
  apply nn
  intro j _
  apply OrderedRing.mul_nonneg (sqW _ _ _)
  have h : 0 ≤ (8*B*g j - 3*B*add4 r y j + 3*S)^2 := OrderedRing.sq_nonneg
  unfold loss sqr add4 at *
  grind

theorem Peak.dual (h : Peak r s t x) (mean : row r t x g = 0) (y : V → K) :
    4*row r t x (sqr g) ≤ 3*row r t x (loss r g y) := by
  have p := squares (x:=x) (r:=r) (t:=t) (score r t x) (row r t x (add4 r y)) g y
  rw [mean] at p
  have u := OrderedRing.mul_le_mul_of_nonneg_left (h.variation y)
    (Std.le_of_lt (OrderedRing.mul_pos (show (0:K)<3 by grind) h.bp))
  have v := OrderedRing.mul_nonneg (Std.le_of_lt h.bp)
    (show 0 ≤ row r t x (add4 r y)^2 from OrderedRing.sq_nonneg)
  apply mulDrop (OrderedRing.mul_pos (show (0:K)<8 by grind) (ppos h.bp 2))
  grind

#print axioms Peak.dual

end
end Array101.Law
