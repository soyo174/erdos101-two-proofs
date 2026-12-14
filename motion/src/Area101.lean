import Deficit101

/-! Sum the areas over the genuinely occupied lines, accounting for the additive error once per line. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} {E : Finset (Quad V)} {β ε : ℝ} {l : Line}

def Drawing.part (P : Drawing E) (l : Line) :=
  E.filter fun e => P.tag e = l

theorem Drawing.sub (P : Drawing E) (l : Line) : P.part l ⊆ E :=
  Finset.filter_subset _ _

theorem Drawing.ratio (P : Drawing E) (p : E.Nonempty) (r : Role V)
    (hr : ∀ e ∈ E, hit P.x P.y (P.tag e) (r e)) (l : Line) :
    size (P.part l) r / size E r ≤ inside E r P.x P.y l := by
  have t : (P.part l).image r ⊆ col (E.image r) P.x P.y l := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ a, b ▸ hr e a⟩
  apply div_le_div_of_nonneg_right _ (pos p r).le
  unfold size
  exact_mod_cast Finset.card_le_card t

theorem Drawing.dominated (P : Drawing E) (p : E.Nonempty) (l : Line) :
    (area (P.part l)/area E)^2 ≤ prod E P.x P.y l := by
  have a := P.ratio p Quad.a (fun e h => (P.inc e h).1) l
  have b := P.ratio p Quad.b (fun e h => (P.inc e h).2.1) l
  have c := P.ratio p Quad.c (fun e h => (P.inc e h).2.2.1) l
  have d := P.ratio p Quad.d (fun e h => (P.inc e h).2.2.2) l
  have ps (r : Role V) := div_nonneg (base (P.part l) r) (base E r)
  have ns (r : Role V) := (in_bounds p r P.x P.y l).1
  have ab := mul_le_mul a b (ps _) (ns _)
  have g := mul_le_mul c d (ps _) (ns _)
  have h := mul_le_mul ab g (mul_nonneg (ps _) (ps _)) (mul_nonneg (ns _) (ns _))
  simp only [div_mul_div_comm,←mul_assoc] at h
  rw [div_pow,area_sq,area_sq,prod]
  exact h

theorem Drawing.discount (P : Drawing E) (h : Large E β) (o : Optimal E β)
    (p : 0 < ε) (s : ε ≤ 1/200) (b : 1280*ε < β^2) :
    (∑ l ∈ E.image P.tag, area (P.part l)) < (1-ε^2/2)*area E := by
  have z := P.deficit h o p s b (fun l => area (P.part l)/area E)
    (fun l _ => div_nonneg (nonneg _) (nonneg _)) (fun l _ => P.dominated h.nz l)
  rw [← Finset.sum_div,div_lt_iff₀ (apos h.nz)] at z
  apply lt_of_le_of_lt _ z
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ t => Finset.mem_union.mpr (Or.inr t)) (fun _ _ _ => nonneg _)

theorem Drawing.cost (P : Drawing E) (h : Large E β) (o : Optimal E β)
    (p : 0 < ε) (s : ε ≤ 1/200) (b : 1280*ε < β^2)
    {B R : ℝ} (bp : 0 < B)
    (upper : ∀ F ⊆ E, (F.card:ℝ) ≤ B * area F + R) :
    (E.card:ℝ) < B*(1-ε^2/2)*area E + R*(E.image P.tag).card := by
  have len : (E.card:ℝ) = ∑ l ∈ E.image P.tag, ((P.part l).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (Finset.card_eq_sum_card_image P.tag E)
  have u := Finset.sum_le_sum (s:=E.image P.tag) (fun l _ => upper _ (P.sub l))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← len] at u
  linarith only [u,mul_lt_mul_of_pos_left (P.discount h o p s b) bp]

end
end Array101
#print axioms Array101.Drawing.cost

