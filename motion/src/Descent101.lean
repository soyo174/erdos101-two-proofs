import Area101
import DescentWindow101

/-! The only fresh geometric input is Redraw. A single auxiliary drawing cannot
in general be restricted to its (monochromatic) occupied parts. -/
namespace Array101.Down
open Classical Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} {E F : Finset (Quad V)} {β ε : ℝ} {M : ℕ}

def Redraw (E : Finset (Quad V)) (β : ℝ) (M : ℕ) : Prop :=
  ∀ F ⊆ E, M ≤ (vert F).card → Large F β → Optimal F β → Nonempty (Drawing F)

theorem Redraw.sub (r : Redraw E β M) (s : F ⊆ E) : Redraw F β M :=
  fun G h => r G (h.trans s)

theorem area_mono (s : F ⊆ E) : area F ≤ area E := by
  have h (r t : Role V) : size F r * size F t ≤ size E r * size E t :=
    mul_le_mul (size_mono s _) (size_mono s _) (base _ _) (base _ _)
  apply le_of_sq_le_sq _ (nonneg E)
  rw [area_sq,area_sq,mul_assoc _ (size F Quad.c),mul_assoc _ (size E Quad.c)]
  exact mul_le_mul (h _ _) (h _ _) (mul_nonneg (base _ _) (base _ _))
    (mul_nonneg (base _ _) (base _ _))

theorem area_cap (E : Finset (Quad V)) : area E ≤ ((vert E).card:ℝ)^2 := by
  let v := ((vert E).card:ℝ)
  have cap (r : Role V) (mem : ∀ e ∈ E, r e ∈ (vert E).toList) : size E r ≤ v := by
    have sub : E.image r ⊆ vert E := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_toList.mp (mem e he)
    unfold size
    exact Nat.cast_le.mpr (Finset.card_le_card sub)
  have a := cap Quad.a (fun _ h => (ends h).1)
  have b := cap Quad.b (fun _ h => (ends h).2.1)
  have c := cap Quad.c (fun _ h => (ends h).2.2.1)
  have d := cap Quad.d (fun _ h => (ends h).2.2.2)
  have ab := mul_le_mul a b (base _ _) (Nat.cast_nonneg _)
  have cd := mul_le_mul c d (base _ _) (Nat.cast_nonneg _)
  have h := mul_le_mul ab cd (mul_nonneg (base _ _) (base _ _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply le_of_sq_le_sq _ (sq_nonneg _)
  change area E ^ 2 ≤ (v ^ 2) ^ 2
  rw [area_sq,mul_assoc _ (size E Quad.c),sq v,sq]
  exact h

/-- Interface adapter: population and cost are required only for the
optimizer, and the tag budget is invoked on its own (fresh) drawing. -/
def window (V : Type) (bp : 0 < β) (ep : 0 < ε)
    (es : ε ≤ 1/200) (eb : 1280*ε < β^2) :
    Window (Finset (Quad V)) ℝ β (ε^2/2) where
  sub F E := F ⊆ E
  refl F := Finset.Subset.refl F
  trans u v := u.trans v
  count E := E.card
  vert E := (Array101.vert E).card
  area := Array101.area
  valid := Valid
  restrict v h := v.sub h
  mono s := area_mono s
  nonneg := Array101.nonneg
  base _ v := v.simple.bound
  cap := area_cap
  large F := Large F β
  promote _ v h rich := ⟨bp,Finset.card_pos.mp h,v.simple,rich⟩
  population _ g := g.population
  optimal F := Optimal F β
  select E := optimize E β
  T := Drawing
  tags F P := (F.image P.tag).card
  few j := by
    obtain ⟨N,h⟩ := code_few V j
    exact ⟨N,fun F P v u => h F P.tag v u P.code⟩
  cost _ P g o B L b u := P.cost g o ep es eb (B:=B) (R:=L) b u

theorem arch : Window.Arch ℝ := by
  intro a b ha
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  exact ⟨n,by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hn⟩

theorem constants (bp : 0 < β) :
    ∃ ε d : ℝ, 0 < ε ∧ ε ≤ 1/200 ∧ 1280*ε < β^2 ∧ 0 < d ∧ 2*d ≤ β*(ε^2/2) := by
  let ε := min (1/200 : ℝ) (β^2/2560)
  have ep : 0 < ε := by unfold ε; positivity
  have es : ε ≤ 1/200 := min_le_left _ _
  have eb : 1280*ε < β^2 := by
    have h : ε ≤ β^2/2560 := min_le_right _ _
    linarith only [h,pow_pos bp 2]
  exact ⟨ε,β*(ε^2/2)/2,ep,es,eb,by positivity,by linarith⟩

/-- Uniform additive remainder, at the very same coefficient used by Redraw. -/
theorem descent (V : Type) (M : ℕ) (β : ℝ) (bp : 0 < β) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ E : Finset (Quad V), Valid E → Redraw E β M →
      (E.card:ℝ) ≤ β * area E + R := by
  obtain ⟨ε,d,ep,es,eb,dp,step⟩ := constants bp
  exact (window V bp ep es eb).bound M arch bp (by positivity) dp step

/-- A large dense family from the scale extraction cannot remain redrawable. -/
theorem exclude (V : Type) {D : ℕ} (hd : 0 < D) (M : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ E : Finset (Quad V), Valid E → (vert E).card ≤ 16*m →
      m^2 ≤ 24*D*E.card → ¬ Redraw E (1/(12288*(D:ℝ))) M := by
  have hp : 0 < 12288*(D:ℝ) := by positivity
  have bp : 0 < 1/(12288*(D:ℝ)) := one_div_pos.mpr hp
  obtain ⟨ε,d,ep,es,eb,dp,step⟩ := constants bp
  exact (window V bp ep es eb).exclude M arch bp (by positivity) dp step hd
    (one_div_mul_cancel hp.ne')

end
end Array101.Down
#print axioms Array101.Down.descent
#print axioms Array101.Down.exclude
