import ApertureBessel101
namespace Array101.Law
open Lean.Grind Classical Aperture101 Aperture101.Variation
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mulPow (a b : K) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero, Semiring.one_mul]
  | succ n ih => rw [Semiring.pow_succ,ih,Semiring.pow_succ a,Semiring.pow_succ b]; grind

theorem ppos (ha : 0 < a) (n : Nat) : 0 < a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos ih ha

theorem pnn (ha : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih ha

theorem pmono (ha : 0 ≤ a) (ab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ b]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih ha)
      (OrderedRing.mul_le_mul_of_nonneg_left ab (pnn (Std.le_trans ha ab) _))

theorem punit {f : K} (h : Box 1 f) (n : Nat) : Box 1 (f^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; unfold Box; grind
  | succ n ih => rw [Semiring.pow_succ]; simpa only [Semiring.one_mul] using ih.prod h

theorem plift {f : K} (h : 1 ≤ f) (n : Nat) : 1 ≤ f^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih =>
    have := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0 ≤ f by grind)
    rw [Semiring.pow_succ]
    grind

theorem sqpos (ne : a ≠ 0) : 0 < a^2 := by
  by_cases h : 0 < a
  · exact ppos h 2
  · have := ppos (show 0 < -a by grind) 2; grind

theorem mulDrop (pos : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  by_cases k : a ≤ b
  · exact k
  have := OrderedRing.mul_lt_mul_of_pos_left (show b < a by grind) pos
  grind

theorem smoothAdd {f g : (V → K) → K} (p : Smooth s x f) (q : Smooth s x g) :
    Smooth s x (fun a => f a + g a) := by
  have h := p.sub ((Aperture101.constant 0).sub q)
  have eq : (fun a => f a + g a) = (fun a => f a - (0 - g a)) := by funext a; grind
  rw [eq]; exact h

theorem smoothPow {f : (V → K) → K} (p : Smooth s x f) (n : Nat) :
    Smooth s x (fun a => f a ^ n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact Aperture101.constant _
  | succ n ih => simp only [Semiring.pow_succ]; exact ih.mul p

theorem smoothSum {f : (V → K) → I → K} (p : ∀ i ∈ u, Smooth s x (fun a => f a i)) :
    Smooth s x (fun a => tot u (f a)) := by
  induction u with
  | nil => simp only [tn]; exact Aperture101.constant _
  | cons i u ih =>
    simp only [tc]
    exact smoothAdd (p i (by simp)) (ih (fun i hi => p _ (by simp [hi])))

def mass (s : List V) (x : V → K) := tot s (fun i => x i ^ 16)
def four (r : Row V E) (x : V → K) (e : E) := x (r.A e) * x (r.B e) * x (r.C e) * x (r.D e)
def score (r : Row V E) (t : List E) (x : V → K) := tot t (fun e => four r x e ^ 6)

theorem smoothMass (s : List V) : Smooth s x (mass s) :=
  smoothSum fun _ h => smoothPow (coord h) _

theorem smoothScore (g : Ground r s t) : Smooth s x (score r t) := by
  refine smoothSum ?_
  intro e he
  obtain ⟨a,b,c,d⟩ := g _ he
  exact smoothPow ((((coord a).mul (coord b)).mul (coord c)).mul (coord d)) _

theorem posMass : 0 ≤ mass s x :=
  nn fun i _ => by have : 0 ≤ (x i ^ 8)^2 := OrderedRing.sq_nonneg; grind

theorem posScore : 0 ≤ score r t x :=
  nn fun e _ => by have : 0 ≤ (four r x e ^ 3)^2 := OrderedRing.sq_nonneg; grind

theorem massAt (hi : a ≠ 0) : 0 < a^16 := by
  have := ppos (sqpos hi) 8; grind

theorem scoreBound (g : Ground r s t) (h : ∀ i ∈ s, Box 1 (x i)) :
    score r t x ≤ (t.length:K) := by
  have z : (t.length:K) = tot t (fun _ => (1:K)) := by rw [const,Semiring.mul_one]
  rw [z]
  refine mono ?_
  intro e he
  obtain ⟨a,b,c,d⟩ := g _ he
  have k := (((h _ a).prod (h _ b)).prod (h _ c)).prod (h _ d)
  simp only [Semiring.one_mul] at k
  exact (punit k 6).2

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem massScale (z : K) : mass s (fun i => z*x i) = z^16 * mass s x := by
  unfold mass
  rw [← distribute]
  exact same (fun _ _ => mulPow _ _ _)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scoreScale (z : K) : score r t (fun i => z*x i) = z^24 * score r t x := by
  unfold score
  rw [← distribute]
  refine same ?_
  intro e _
  change (four r _ _)^6 = z^24 * (four r x e)^6
  have h : four r (fun i => z*x i) e = z^4 * four r x e := by unfold four; grind
  rw [h,mulPow]
  grind

end
end Array101.Law
