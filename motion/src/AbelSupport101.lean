import ExtremalAspect101
import PencilDelete101

/-! A full rectangular subtable of outer labels, with inner labels
strictly inside the corresponding segments, has a singleton inner fiber.
No convex geometry, continuity, or torsion hypothesis is needed. -/
namespace Array101.Abel
open Lean.Grind Classical Aperture101 Aperture101.Variation Array101.Law
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1600000
variable {V E K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {r : Row V E} {s : List V} {t : List E} {u : List I}
  {a b c d : K} {x w : V → K}

variable {g f : E → K} {y : V → K} {l : List E}

def Sharp (t : List E) (g f : E → K) : Prop :=
  ∀ e ∈ t, ∀ e' ∈ t, g e = g e' → f e = f e' → e = e'

def Complete (l : List E) (r : Row V E) : Prop :=
  ∀ e ∈ l, ∀ e' ∈ l, ∃ p ∈ l, r.A p = r.A e ∧ r.C p = r.C e'

/-- A maximin slope among the outer-label fibers. -/
theorem pivot (r : Row V E) (g : E → K) (ne : l ≠ []) :
    ∃ e ∈ l, (∀ j ∈ l, r.A j = r.A e → g e ≤ g j) ∧
      (∀ i ∈ l, ∃ j ∈ l, r.A j = r.A i ∧ g j ≤ g e) := by
  have small : ∀ i ∈ l, ∃ j ∈ l, r.A j = r.A i ∧
      ∀ k ∈ l, r.A k = r.A i → g j ≤ g k := by
    intro i hi
    let b := Pencil.part r.A (r.A i) l
    have yes : i ∈ b := by simp [b,Pencil.part,hi]
    obtain ⟨j,hj,jm⟩ := Pencil.min_on b g (by intro z; rw [z] at yes; contradiction)
    simp [b,Pencil.part] at hj
    exact ⟨j,hj.1,hj.2,fun k hk eq => jm k (by simp [b,Pencil.part,hk,eq])⟩
  have total : ∀ i, ∃ j, i ∈ l → j ∈ l ∧ r.A j = r.A i ∧
      ∀ k ∈ l, r.A k = r.A i → g j ≤ g k := by
    intro i
    by_cases h : i ∈ l
    · obtain ⟨j,hj⟩ := small i h
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun q => False.elim (h q)⟩
  let w (i) := Classical.choose (total i)
  have hw := fun i => Classical.choose_spec (total i)
  obtain ⟨i,hi,im⟩ := Pencil.min_on l (fun i => -g (w i)) ne
  obtain ⟨wi,eq,mi⟩ := hw i hi
  refine ⟨w i,wi,fun j hj a => mi _ hj (a.trans eq),?_⟩
  intro j hj
  obtain ⟨wj,b,_⟩ := hw j hj
  refine ⟨w j,wj,b,?_⟩
  have h : -g (w i) ≤ -g (w j) := im j hj
  grind

private theorem leftRight (s t a b h k : K) (m : s ≤ t) (n : a ≤ b) :
    h + t*a - (k + s*a) ≤ h + t*b - (k + s*b) := by
  have := OrderedRing.mul_le_mul_of_nonneg_left n (show 0 ≤ t-s by grind)
  grind

private theorem tight (a b c s t j k : K) (ab : a+1 ≤ b) (bc : b+1 ≤ c)
    (ha : s*a+j ≤ t*a+k) (hb : s*b+j = t*b+k) (hc : s*c+j ≤ t*c+k) :
    s = t ∧ j = k := by
  have m : s = t := by
    rcases (show s ≤ t ∨ t ≤ s from Std.le_total) with lt|gt
    · have := OrderedRing.mul_le_mul_of_nonneg_left ab (show 0 ≤ t-s by grind)
      grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left bc (show 0 ≤ s-t by grind)
      grind
  grind

theorem solitary (ne : l ≠ []) (sub : ∀ e ∈ l, e ∈ t) (full : Complete l r)
    (gap : Gap r t x) (lit : Light t r x y g f) (sharp : Sharp t g f) :
    ∃ e ∈ l, ∀ j ∈ l, r.B j = r.B e → j = e := by
  obtain ⟨e,he,mins,maxs⟩ := pivot r g ne
  have lowC : ∀ j ∈ l, g e*x (r.C j)+f e ≤ y (r.C j) := by
    intro j hj
    obtain ⟨p,hp,a,c⟩ := full e he j hj
    have m := mins p hp a
    obtain ⟨ab,bc,_⟩ := gap p (sub _ hp) p (sub _ hp)
    have pa := lit p (sub _ hp) _ (.inl rfl)
    have ea := lit e (sub _ he) _ (.inl rfl)
    have pc := lit p (sub _ hp) _ (.inr (.inr (.inl rfl)))
    have := leftRight _ _ _ _ (f p) (f e) m (show x (r.A p) ≤ x (r.C p) by grind)
    grind
  have lowA : ∀ j ∈ l, g e*x (r.A j)+f e ≤ y (r.A j) := by
    intro j hj
    obtain ⟨p,hp,a,m⟩ := maxs j hj
    obtain ⟨ab,bc,_⟩ := gap p (sub _ hp) p (sub _ hp)
    have pa := lit p (sub _ hp) _ (.inl rfl)
    have pc := lit p (sub _ hp) _ (.inr (.inr (.inl rfl)))
    have cp := lowC p hp
    have := leftRight _ _ _ _ (f e) (f p) m (show x (r.A p) ≤ x (r.C p) by grind)
    grind
  refine ⟨e,he,?_⟩
  intro j hj eq
  obtain ⟨ab,bc,_⟩ := gap j (sub _ hj) j (sub _ hj)
  have ja := lit j (sub _ hj) _ (.inl rfl)
  have jb := lit j (sub _ hj) _ (.inr (.inl rfl))
  have jc := lit j (sub _ hj) _ (.inr (.inr (.inl rfl)))
  have eb := lit e (sub _ he) _ (.inr (.inl rfl))
  obtain ⟨m,n⟩ := tight _ _ _ (g e) (g j) (f e) (f j) ab bc
    (by rw [← ja]; exact lowA _ hj) (by rw [← jb,eq,eb]) (by rw [← jc]; exact lowC _ hj)
  exact sharp j (sub _ hj) e (sub _ he) m.symm n.symm

end
end Array101.Abel

#print axioms Array101.Abel.solitary