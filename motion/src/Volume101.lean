import Array101

/-! Pair uniqueness bounds every pair of part sizes and the total population. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} {E F : Finset (Quad V)} {r s t u : Role V} {β : ℝ}

structure Large (E : Finset (Quad V)) (β : ℝ) : Prop where
  pos : 0 < β
  nz : E.Nonempty
  simple : Simple E
  rich : β * area E ≤ E.card

def Caps (E : Finset (Quad V)) (β : ℝ) (r s : Role V) :=
  β * size E r * size E s ≤ area E

theorem Caps.flip (h : Caps E β r s) : Caps E β s r := by
  unfold Caps at *
  rwa [mul_right_comm]

theorem Large.caps (h : Large E β) (x : Unique E t u)
    (eqn : area E^2 = size E r * size E s * size E t * size E u) : Caps E β r s := by
  apply le_of_mul_le_mul_left _ (apos h.nz)
  calc
    area E*(β * size E r * size E s) = (β*area E)*(size E r*size E s) := by ring
    _ ≤ (size E t*size E u)*(size E r*size E s) :=
      mul_le_mul_of_nonneg_right (h.rich.trans x.bound) (mul_nonneg (base _ _) (base _ _))
    _ = area E*area E := by rw [← sq,eqn];ring

theorem Large.ab (h : Large E β) : Caps E β Quad.a Quad.b :=
  h.caps h.simple.cd (area_sq _)
theorem Large.ac (h : Large E β) : Caps E β Quad.a Quad.c :=
  h.caps h.simple.bd (by rw [area_sq];ring)
theorem Large.ad (h : Large E β) : Caps E β Quad.a Quad.d :=
  h.caps h.simple.bc (by rw [area_sq];ring)
theorem Large.bc (h : Large E β) : Caps E β Quad.b Quad.c :=
  h.caps h.simple.ad (by rw [area_sq];ring)
theorem Large.bd (h : Large E β) : Caps E β Quad.b Quad.d :=
  h.caps h.simple.ac (by rw [area_sq];ring)
theorem Large.cd (h : Large E β) : Caps E β Quad.c Quad.d :=
  h.caps h.simple.ab (by rw [area_sq];ring)

theorem Large.column (h : Large E β) (a : Caps E β r s) (b : Caps E β r t)
    (c : Unique E s t) : β^3 * size E r^2 ≤ area E := by
  apply le_of_mul_le_mul_left _ (apos h.nz)
  have p := h.pos
  unfold Caps at a b
  calc
    area E * (β^3 * size E r ^ 2) = (β*area E)*(β * size E r)^2 := by ring
    _ ≤ (size E s * size E t)*(β * size E r)^2 :=
      mul_le_mul_of_nonneg_right (h.rich.trans c.bound) (sq_nonneg _)
    _ = (β*size E r*size E s)*(β*size E r*size E t) := by ring
    _ ≤ _ := mul_le_mul a b (mul_nonneg (mul_nonneg p.le (base _ _)) (base _ _)) (nonneg _)

theorem vert_sum (E : Finset (Quad V)) :
    ((vert E).card:ℝ) ≤ size E Quad.a + size E Quad.b + size E Quad.c + size E Quad.d := by
  unfold vert size
  norm_cast
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add_right (Finset.card_union_le _ _) _

theorem Large.population (h : Large E β) :
    β^3 * ((vert E).card:ℝ)^2 ≤ 16 * area E := by
  let a := size E Quad.a
  let b := size E Quad.b
  let c := size E Quad.c
  let d := size E Quad.d
  have eqn : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have p := h.pos
  calc
    _ ≤ β^3 * (a+b+c+d)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (vert_sum E) 2) (by positivity)
    _ ≤ β^3 * (4*(a^2+b^2+c^2+d^2)) := mul_le_mul_of_nonneg_left eqn (by positivity)
    _ ≤ _ := by
      dsimp only [a,b,c,d]
      linarith only [h.column h.ab h.ac h.simple.bc,
        h.column h.ab.flip h.bc h.simple.ac,h.column h.ac.flip h.bc.flip h.simple.ab,
        h.column h.ad.flip h.bd.flip h.simple.ab]

theorem vert_positive (h : E.Nonempty) : (vert E).Nonempty := by
  obtain ⟨e,m⟩ := h
  exact ⟨e.a,Finset.mem_toList.mp (ends m).1⟩

theorem card_le (h : Simple E) : E.card ≤ (vert E).card^2 := by
  have sub (r : Role V) (p : ∀ e ∈ E, r e ∈ (vert E).toList) :
      (E.image r).card ≤ (vert E).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_toList.mp (p e m)
  rw [sq]
  exact h.ab.count.trans (Nat.mul_le_mul
    (sub _ fun _ m => (ends m).1) (sub _ fun _ m => (ends m).2.1))

end
end Array101
#print axioms Array101.Large.population

