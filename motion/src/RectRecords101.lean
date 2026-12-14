import Std

/-! Rectangle argument for #101: finite core of the record-set truncation.
No measure, completeness, smoothness or limiting assumption is hidden in this file.
The scalar type uses only the ordered field interface of Lean's standard library. -/

namespace Rect101
open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

def Inside (L x : K) := 0 ≤ x ∧ x ≤ L

/-- Seen from the left endpoint. -/
def Left (E : K → K) (t : K) := ∀ s, 0 ≤ s → s ≤ t → s - E s ≤ t - E t

/-- Forward record and backward record, in one coordinate system. -/
def Record (L : K) (E : K → K) (t : K) :=
  Left E t ∧ ∀ s, t ≤ s → s ≤ L → t - E t ≤ s - E s

def Flip (L : K) (E : K → K) (t : K) := E L - E (L - t)

theorem flip_record {E : K → K} {L t : K} :
    Left (Flip L E) (L - t) ↔ ∀ s, t ≤ s → s ≤ L → t - E t ≤ s - E s := by
  unfold Left Flip
  constructor
  · intro h s ht hs
    have h' := h (L - s) (by grind) (by grind)
    have e : L - (L - s) = s := by grind
    have d : L - (L - t) = t := by grind
    rw [e, d] at h'
    grind
  intro h u hu hv
  have h' := h (L-u) (by grind) (by grind)
  have d : L - (L - t) = t := by grind
  rw [d]
  grind

/-- This hypothesis is just maximization of a continuous function on each
closed initial interval. m is the running maximum of t - E(t). -/
structure Peak (L : K) (E m : K → K) : Prop where
  grow : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → E s ≤ E t
  upper : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → s - E s ≤ m t
  witness : ∀ t, Inside L t → ∃ s, 0 ≤ s ∧ s ≤ t ∧ m t = s - E s

namespace Peak
variable {L : K} {E m : K → K} {x y : K}
theorem inc (h : Peak L E m) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    m x ≤ m y ∧ m y - m x ≤ y - x := by
  obtain ⟨t, ht, htx, hm⟩ := h.witness x ⟨hx, by grind⟩
  obtain ⟨s, hs, hsy, hn⟩ := h.witness y ⟨by grind, hy⟩
  have up := h.upper t y ht (by grind) hy
  by_cases h' : s ≤ x
  · have u := h.upper s x hs h' (by grind)
    grind
  have a := h.grow x s hx (by grind) (by grind)
  have b := h.upper x x hx (by grind) (by grind)
  grind

theorem flat (h : Peak L E m) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L)
    (bad : ∀ z, x ≤ z → z ≤ y → ¬Left E z) : m y = m x := by
  have a := (h.inc hx hxy hy).1
  obtain ⟨s, hs, hsy, hn⟩ := h.witness y ⟨by grind, hy⟩
  have guard : Left E s := by
    intro v hv hvs
    have u := h.upper v y hv (by grind) hy
    grind
  have sx : s ≤ x := by
    apply Classical.byContradiction
    intro hn'
    exact bad s (by grind) hsy guard
  have b := h.upper s x hs sx (by grind)
  grind
end Peak

/-- Ordered bad intervals with disjoint interiors. No disjointness lemma or
finite grid restriction needed: the left bound advances with every interval. -/
def Gaps (L : K) (E : K → K) : K → List (K × K) → Prop
  | _, [] => True
  | u, (a,b) :: r => u ≤ a ∧ a ≤ b ∧ b ≤ L ∧
      (∀ z, a ≤ z → z ≤ b → ¬Left E z) ∧ Gaps L E b r

def lengths : List (K × K) → K
  | [] => 0
  | (a,b) :: r => b - a + lengths r

theorem Peak.bill {L u : K} {E m : K → K} {l : List (K × K)}
    (h : Peak L E m) (g : Gaps L E u l) (hu : Inside L u) :
    lengths l + m L - m u ≤ L - u := by
  induction l generalizing u with
  | nil =>
    have z := (h.inc hu.1 hu.2 (by grind)).2
    simp only [lengths]
    grind
  | cons p t ih =>
    obtain ⟨a,b⟩ := p
    simp only [Gaps] at g
    obtain ⟨hua,hab,hb,bad,tail⟩ := g
    have hu' := hu.1
    have z := ih tail ⟨by grind, hb⟩
    have flat := h.flat (by grind) hab hb bad
    have inc := (h.inc hu' hua (by grind)).2
    simp only [lengths]
    grind

/-- Closed inner intervals alone suffice by inner exhaustion of open bad
sets. No absolute-continuity or derivative theorem for running maxima. -/
theorem Peak.bad_length {L : K} {E m : K → K} {l : List (K × K)}
    (h : Peak L E m) (hL : 0 ≤ L) (g : Gaps L E 0 l) :
    lengths l ≤ E L - E 0 := by
  obtain ⟨s,hs,hs',e⟩ := h.witness 0 ⟨by grind, hL⟩
  have s0 : s = 0 := by grind
  rw [s0] at e
  have h' := h.bill g ⟨by grind, hL⟩
  have u := h.upper L L hL (by grind) (by grind)
  grind

/-- Closed ordered-field version of |u-v| ≤ D. -/
def Band (D u v : K) := u - v ≤ D ∧ v - u ≤ D

/-- Absolute scalar difference. -/
noncomputable def dist (x y : K) : K := by
  classical
  exact if x ≤ y then y - x else x - y

theorem Band.plus {D E u v w : K} (a : Band D u v) (b : Band E v w) :
    Band (D + E) u w := by
  unfold Band at *
  grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Band.swap {D u v : K} (a : Band D u v) : Band D v u := ⟨a.2, a.1⟩

/-- A primitive on one coordinate line; C is the bound for the main
field, and E is a primitive of the absolute error. -/
def Along (L C : K) (F E : K → K) :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
    Band (C * (t - s) + (E t - E s)) (F s) (F t)

theorem Along.record {L C t s : K} {F E : K → K} (a : Along L C F E)
    (ht : Inside L t) (good : Record L E t) (hs : Inside L s) :
    Band ((C + 1) * dist t s) (F t) (F s) := by
  classical
  unfold dist
  split
  · next h =>
      have up := good.2 s h hs.2
      have w := a t s ht.1 h hs.2
      have eq : (C + 1) * (s - t) = C * (s - t) + (s - t) := by grind
      rw [eq]
      unfold Band at *
      grind
  · next h =>
      have le : s ≤ t := by grind
      have up := good.1 s hs.1 le
      have w := (a s t hs.1 le ht.2).swap
      have eq : (C + 1) * (t - s) = C * (t - s) + (t - s) := by grind
      rw [eq]
      unfold Band at *
      grind

structure Axes (W H C : K) (A X Y : K → K → K) : Prop where
  row : ∀ y, Inside H y → Along W C (fun x => A x y) (fun x => X x y)
  col : ∀ x, Inside W x → Along H C (A x) (Y x)

def Good (W H : K) (X Y : K → K → K) (x y : K) :=
  Inside W x ∧ Inside H y ∧ Record W (fun s => X s y) x ∧ Record H (Y x) y

/-- The corner is allowed to be bad. Only one record on each axis is used. -/
theorem Axes.corner {W H C : K} {A X Y : K → K → K} {x y u v : K}
    (a : Axes W H C A X Y) (hx : Inside W x) (hy : Inside H y)
    (hu : Inside W u) (hv : Inside H v)
    (p : Record W (fun s => X s y) x) (q : Record H (Y u) v) :
    Band ((C + 1) * (dist x u + dist v y)) (A x y) (A u v) := by
  have h := (a.row y hy).record hx p hu
  have k := (a.col u hu).record hv q hy
  have z := h.plus k.swap
  have eq : (C + 1) * (dist x u + dist v y) =
      (C + 1) * dist x u + (C + 1) * dist v y := by grind
  rw [eq]
  exact z

theorem Axes.lipschitz {W H C : K} {A X Y : K → K → K} {x y u v : K}
    (a : Axes W H C A X Y) (p : Good W H X Y x y) (q : Good W H X Y u v) :
    Band ((C + 1) * (dist x u + dist y v)) (A x y) (A u v) := by
  have d : dist y v = dist v y := by
    unfold dist
    split <;> split <;> grind
  rw [d]
  exact a.corner p.1 p.2.1 q.1 q.2.1 p.2.2.1 q.2.2.2

/-- D(x,y)=∫₀ʸ a'(x,t)dt and R(x,y)=∫₀ˣ b'(s,y)ds.
M(x,y) is the total divergence over the lower-left subrectangle. -/
def Balance (W H : K) (D R M : K → K → K) :=
  ∀ x y, Inside W x → Inside H y →
    D x y - D 0 y + (R x y - R x 0) = M x y

def primitive (D R : K → K → K) (x y : K) := D x y - R x 0

/-- The positive-coordinate formula for the horizontal increment uses
only flux balance, not parameter differentiation under the integral. -/
theorem Balance.jump {W H : K} {D R M : K → K → K} {x u y : K}
    (b : Balance W H D R M) (hx : Inside W x) (hu : Inside W u) (hy : Inside H y) :
    primitive D R u y - primitive D R x y =
      (M u y - R u y) - (M x y - R x y) := by
  have a := b _ _ hx hy
  have e := b _ _ hu hy
  unfold primitive
  grind

theorem Balance.axes {W H C : K} {D R M X Y : K → K → K}
    (b : Balance W H D R M)
    (v : ∀ x, Inside W x → Along H C (D x) (Y x))
    (h : ∀ y, Inside H y →
      Along W C (fun x => M x y - R x y) (fun x => X x y)) :
    Axes W H C (primitive D R) X Y := by
  constructor
  · intro y hy x u hx hxu hu
    have inc := b.jump ⟨hx, by grind⟩ ⟨by grind, hu⟩ hy
    have est := h y hy x u hx hxu hu
    dsimp only at est
    unfold Band at *
    grind
  intro x hx y w hy hyw hw
  have est := v x hx y w hy hyw hw
  unfold Band primitive at *
  grind

theorem Balance.lipschitz {W H C : K} {D R M X Y : K → K → K} {x y u w : K}
    (b : Balance W H D R M)
    (v : ∀ x, Inside W x → Along H C (D x) (Y x))
    (h : ∀ y, Inside H y →
      Along W C (fun x => M x y - R x y) (fun x => X x y))
    (p : Good W H X Y x y) (q : Good W H X Y u w) :
    Band ((C+1) * (dist x u + dist y w))
      (primitive D R x y) (primitive D R u w) :=
  (b.axes v h).lipschitz p q

end Rect101
