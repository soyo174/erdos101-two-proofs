import Volume101

/-! Every endpoint in a maximizer of the penalized edge count is popular. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} {E F : Finset (Quad V)} {r s t u : Role V} {β : ℝ}

def Optimal (E : Finset (Quad V)) (β : ℝ) :=
  ∀ F ⊆ E, (F.card:ℝ) - β * area F ≤ (E.card:ℝ) - β * area E

theorem optimize (E : Finset (Quad V)) (β : ℝ) :
    ∃ F ⊆ E, Optimal F β ∧ (E.card:ℝ) - β * area E ≤ (F.card:ℝ) - β * area F := by
  obtain ⟨F,h,m⟩ := E.powerset.exists_max_image
    (fun F => (F.card:ℝ)-β*area F) ⟨E,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  exact ⟨F,Finset.mem_powerset.mp h,fun G g =>
    m G (Finset.mem_powerset.mpr (g.trans (Finset.mem_powerset.mp h))),
    m E (Finset.mem_powerset.mpr (Finset.Subset.refl _))⟩

def Factor (r s t u : Role V) :=
  ∀ E, area E^2 = size E r * (size E s * size E t * size E u)

theorem factor_a : Factor (@Quad.a V) Quad.b Quad.c Quad.d := by intro E; rw [area_sq];ring
theorem factor_b : Factor (@Quad.b V) Quad.a Quad.c Quad.d := by intro E; rw [area_sq];ring
theorem factor_c : Factor (@Quad.c V) Quad.a Quad.b Quad.d := by intro E; rw [area_sq];ring
theorem factor_d : Factor (@Quad.d V) Quad.a Quad.b Quad.c := by intro E; rw [area_sq];ring

theorem image_mono (h : F ⊆ E) (r : Role V) : F.image r ⊆ E.image r := by
  intro i hi
  obtain ⟨e,m,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image_of_mem _ (h m)

theorem size_mono (h : F ⊆ E) (r : Role V) : size F r ≤ size E r := by
  unfold size
  exact_mod_cast Finset.card_le_card (image_mono h r)

def fiber (E : Finset (Quad V)) (r : Role V) (v : V) := E.filter fun e => r e = v
def omitAt (E : Finset (Quad V)) (r : Role V) (v : V) := E.filter fun e => r e ≠ v

theorem Factor.loss (f : Factor r s t u) {v : V} (m : v ∈ E.image r) :
    area E ≤ 2*size E r * (area E-area (omitAt E r v)) := by
  let H := omitAt E r v
  have sub : H ⊆ E := Finset.filter_subset _ _
  have miss : v ∉ H.image r := by
    intro g
    obtain ⟨e,k,w⟩ := Finset.mem_image.mp g
    exact (Finset.mem_filter.mp k).2 w
  have l : size H r + 1 ≤ size E r := by
    have lt := Finset.card_lt_card (show H.image r ⊂ E.image r from
      ⟨image_mono sub r,fun same => miss (same m)⟩)
    unfold size
    exact_mod_cast Nat.succ_le_of_lt lt
  have z : area H^2 * size E r ≤ (size E r - 1)*area E^2 := by
    have hm := mul_le_mul (mul_le_mul (size_mono sub s) (size_mono sub t)
      (base _ _) (base _ _)) (size_mono sub u) (base _ _) (mul_nonneg (base _ _) (base _ _))
    have p := mul_le_mul (show size H r ≤ size E r - 1 by linarith)
      hm (mul_nonneg (mul_nonneg (base _ _) (base _ _)) (base _ _))
        (show 0 ≤ size E r - 1 by linarith [base H r])
    rw [f H,f E]
    exact (mul_le_mul_of_nonneg_right p (base E r)).trans_eq (by ring)
  obtain ⟨e,k,_⟩ := Finset.mem_image.mp m
  have a := apos (show E.Nonempty from ⟨e,k⟩)
  apply le_of_mul_le_mul_left _ a
  change area E * area E ≤ area E * (2 * size E r * (area E - area H))
  linarith only [z,mul_nonneg (base E r) (sq_nonneg (area E - area H))]

theorem Optimal.degree (o : Optimal E β) (p : 0 < β) (f : Factor r s t u)
    {v : V} (m : v ∈ E.image r) :
    β * area E ≤ 2*size E r * (fiber E r v).card := by
  have l := mul_le_mul_of_nonneg_left (f.loss m) p.le
  have k := o (omitAt E r v) (Finset.filter_subset _ _)
  have q : ((fiber E r v).card:ℝ) + (omitAt E r v).card = E.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=E) (fun e => r e = v)
  have b : β*(area E - area (omitAt E r v)) ≤ (fiber E r v).card := by linarith only [q,k]
  linarith only [l,mul_le_mul_of_nonneg_left b (base E r)]

end
end Array101
#print axioms Array101.Optimal.degree

