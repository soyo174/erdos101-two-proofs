import Tags101
import Optimal101

/-! A second realization may have coincidences, recorded with multiplicity. -/
namespace Array101
open Classical CapVal101 Split101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2600000
variable {V : Type} {E F : Finset (Quad V)} {r s t u : Role V}
  {β ε : ℝ} {l : Line} {x y : V → ℝ}

structure Drawing (E : Finset (Quad V)) where
  x : V → ℝ
  y : V → ℝ
  tag : Quad V → Line
  inc : ∀ e ∈ E, hit x y (tag e) e.a ∧ hit x y (tag e) e.b ∧
    hit x y (tag e) e.c ∧ hit x y (tag e) e.d
  ab : Separated x (E.image Quad.a) (E.image Quad.b)
  bc : Separated x (E.image Quad.b) (E.image Quad.c)
  cd : Separated x (E.image Quad.c) (E.image Quad.d)
  spread : ∀ l, ∃ i ∈ vert E, ¬ hit x y l i
  code : Code E tag

def inside (E : Finset (Quad V)) (r : Role V) (x y : V → ℝ) (l : Line) :=
  Split101.dist (E.image r) x y l
def off (E : Finset (Quad V)) (r : Role V) (x y : V → ℝ) (l : Line) :=
  (E.image r).filter (fun i => ¬ hit x y l i)

theorem in_bounds (p : E.Nonempty) (r : Role V) (x y : V → ℝ) (l : Line) :
    0 ≤ inside E r x y l ∧ inside E r x y l ≤ 1 := by
  have a := pos p r
  unfold inside Split101.dist
  refine ⟨by positivity,(div_le_iff₀ a).mpr ?_⟩
  rw [one_mul]
  unfold size
  exact_mod_cast Finset.card_filter_le _ _

theorem off_size (p : E.Nonempty) (h : 1 - 320*ε ≤ inside E r x y l) :
    ((off E r x y l).card:ℝ) ≤ 320*ε*size E r := by
  have d := (le_div_iff₀ (pos p r)).mp h
  have n : ((col (E.image r) x y l).card:ℝ) + (off E r x y l).card = size E r := by
    unfold size
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=E.image r) (hit x y l)
  linarith only [d,n]

theorem Unique.escape (h : Unique E r s) (z : V) (x y : V → ℝ) (l : Line) :
    ((fiber E r z).filter (fun e => ¬ hit x y l (s e))).card ≤ (off E s x y l).card := by
  apply Finset.card_le_card_of_injOn s
  · intro e he
    obtain ⟨k,w⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp k).1,w⟩
  · intro e he f hf a
    obtain ⟨i,j⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
    obtain ⟨g,k⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hf).1
    exact h _ i _ g (j.trans k.symm) a

theorem escape_pair (hs : Unique E r s) (ht : Unique E r t)
    (sep : Separated x (E.image s) (E.image t)) (tag : Quad V → Line)
    (inc : ∀ e ∈ E, hit x y (tag e) (r e) ∧ hit x y (tag e) (s e) ∧ hit x y (tag e) (t e))
    {z : V} (out : ¬ hit x y l z) :
    (fiber E r z).card ≤ (off E s x y l).card + (off E t x y l).card := by
  have sub : fiber E r z ⊆
      ((fiber E r z).filter (fun e => ¬ hit x y l (s e))) ∪
      ((fiber E r z).filter (fun e => ¬ hit x y l (t e))) := by
    intro e he
    obtain ⟨m,q⟩ := Finset.mem_filter.mp he
    by_cases a : hit x y l (s e)
    · refine Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,?_⟩))
      intro b
      obtain ⟨u,v,w⟩ := inc e m
      have ne := (sep _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ m)).ne
      have eqn := (unique ne v w).trans (unique ne a b).symm
      rw [eqn,q] at u
      exact out u
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,a⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hs.escape z x y l) (ht.escape z x y l)))

theorem no_escape (h : Large E β) (o : Optimal E β)
    (p : 0 < ε) (b : 1280*ε < β^2) (f : Factor r s t u)
    (hs : Unique E r s) (ht : Unique E r t)
    (cs : Caps E β r s) (ct : Caps E β r t)
    (is : 1 - 320*ε ≤ inside E s x y l) (it : 1 - 320*ε ≤ inside E t x y l)
    (sep : Separated x (E.image s) (E.image t)) (tag : Quad V → Line)
    (inc : ∀ e ∈ E, hit x y (tag e) (r e) ∧ hit x y (tag e) (s e) ∧ hit x y (tag e) (t e))
    (z : V) (m : z ∈ E.image r) : hit x y l z := by
  by_contra out
  have d : ((fiber E r z).card:ℝ) ≤ ((off E s x y l).card:ℝ) + (off E t x y l).card := by
    exact_mod_cast escape_pair hs ht sep tag inc out
  have hi := d.trans (add_le_add (off_size h.nz is) (off_size h.nz it))
  have lo := o.degree h.pos f m
  have hp := pos h.nz r
  unfold Caps at cs ct
  have err : β^2 * area E ≤ 1280*ε * area E := by
    linarith only [mul_le_mul_of_nonneg_left hi (mul_pos h.pos hp).le,
      mul_le_mul_of_nonneg_left lo h.pos.le, mul_le_mul_of_nonneg_left cs p.le,
      mul_le_mul_of_nonneg_left ct p.le]
  exact err.not_gt (mul_lt_mul_of_pos_right b (apos h.nz))

end
end Array101
#print axioms Array101.no_escape

