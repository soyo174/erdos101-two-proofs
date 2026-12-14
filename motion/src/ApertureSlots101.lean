import ApertureBarrier101
/- Closed crossing counts between two incident marks via half-open angular slots.
   No genericity of the label coordinates is required, even at vertically aligned labels. -/
namespace Aperture101.Radar
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V K M : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f z : Quad V} {r : Nat}

def before (x y : V→K) (Z : Quad V→K×K) (i : V) (e : Quad V) (j : V) :=
  (x i < x j ∧ y j < val Z e (x j)) ∨ (x j < x i ∧ val Z e (x j) < y j)

def slot (s : List V) (x y : V→K) (Z : Quad V→K×K) (i : V) (e : Quad V) :=
  (Net.part s (before x y Z i e)).length

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem slot_bound (s : List V) (x y : V→K) (Z : Quad V→K×K) (i : V) (e : Quad V) :
    slot s x y Z i e ≤ s.length := List.Sublist.length_le List.filter_sublist

theorem closed (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (he : e∈t) :
    CapAD101.pop s (fun j=>y j=val Z e (x j)) ≤ 4 := by
  have m := g.g.vertices _ he
  have ne : e.a ≠ e.b := by
    have := Variation.order sep he
    grind
  refine Nat.le_trans (CapAD101.mass_mono ?_) (thin _ m.1 _ m.2.1 ne)
  intro j _
  have h : y j=val Z e (x j) →
      orient3 (point x y j) (point x y e.a) (point x y e.b) = 0 := by
    intro k
    rw [coord_expr,k,sh _ he e.a (.inl rfl),sh _ he e.b (.inr (.inl rfl))]
    unfold val; grind
  unfold CapAD101.tick
  split <;> split <;> grind

theorem slot_tick (ei : y i=val Z e (x i)) (fi : y i=val Z f (x i))
    (le : (Z e).1 ≤ (Z f).1) (j : V) :
    CapAD101.tick (meets x y Z e f j)+CapAD101.tick (before x y Z i e j) ≤
    CapAD101.tick (before x y Z i f j)+CapAD101.tick (y j=val Z f (x j)) := by
  have hi : x i ≤ x j → val Z e (x j) ≤ val Z f (x j) := by
    intro ij
    have := OrderedRing.mul_nonneg (show 0 ≤ (Z f).1-(Z e).1 by grind) (show 0 ≤ x j-x i by grind)
    unfold val at *;grind
  have lo : x j ≤ x i → val Z f (x j) ≤ val Z e (x j) := by
    intro ji
    have := OrderedRing.mul_nonneg (show 0 ≤ (Z f).1-(Z e).1 by grind) (show 0 ≤ x i-x j by grind)
    unfold val at *;grind
  unfold CapAD101.tick before meets
  grind

theorem slot_near (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (he : e∈t) (hf : f∈t)
    (ie : attends e i) (fi : attends f i) (le : (Z e).1 ≤ (Z f).1) :
    dist s x y Z e f + slot s x y Z i e ≤ slot s x y Z i f + 4 := by
  unfold slot dist
  rw [← Harvest.mtick,← Harvest.mtick,← Harvest.mtick,← Harvest.msum]
  have b := closed g thin sh sep hf
  refine Nat.le_trans ?_ (Nat.add_le_add_left b _)
  unfold CapAD101.pop
  rw [← Harvest.msum]
  exact CapAD101.mass_mono fun j _ => slot_tick (sh _ he _ ie) (sh _ hf _ fi) le j

theorem slot_block (g : FrameGraph s t (point x y)) (thin : ThinLines s (point x y))
    (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) (he : e∈t) (hf : f∈t)
    (ie : attends e i) (fi : attends f i) (pos : 4≤r)
    (same : slot s x y Z i e / r = slot s x y Z i f / r) :
    dist s x y Z e f ≤ 2*r := by
  have u := Nat.mod_add_div (slot s x y Z i e) r
  have v := Nat.mod_add_div (slot s x y Z i f) r
  rw [same] at u
  have a := Nat.mod_lt (slot s x y Z i e) (show 0<r by omega)
  have b := Nat.mod_lt (slot s x y Z i f) (show 0<r by omega)
  rcases Std.le_total (a:=(Z e).1) (b:=(Z f).1) with le|ge
  · have := slot_near g thin sh sep he hf ie fi le
    omega
  · rw [flip]
    have := slot_near g thin sh sep hf he fi ie ge
    omega

end
end Aperture101.Radar
