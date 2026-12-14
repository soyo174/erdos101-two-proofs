import AbelWords101
import HolonomyCubic101

/-! The only density-Hales-Jewett input is an explicit finite
certificate. The index type need not be a particular Fin n. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol
variable {m d : Nat}
structure HJ (m d : Nat) where
  I : Type
  coords : List I
  full : ∀ i, i ∈ coords
  words : List (I → Letter m)
  pop : 0 < words.length
  patterns : List (Pattern I m)
  take : ∀ P : (I → Letter m) → Prop, words.length ≤ d * count words P →
    ∃ l ∈ patterns, (∃ i, l i = none) ∧ ∀ a, P (fill l a)

theorem maximum {l : List I} (f : I → Nat) (ne : 0 < l.length) :
    ∃ i ∈ l, ∀ j ∈ l, f j ≤ f i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases emp : l = []
    · subst l; exact ⟨a,by simp,by simp⟩
    obtain ⟨b,hb,big⟩ := ih (List.length_pos_iff.mpr emp)
    by_cases ab : f a ≤ f b
    · exact ⟨b,by simp [hb],fun j hj => by
        rcases List.mem_cons.mp hj with rfl|e
        · exact ab
        exact big j e⟩
    exact ⟨a,by simp,fun j hj => by
      rcases List.mem_cons.mp hj with rfl|e
      · exact Nat.le_refl _
      have := big j e; omega⟩

theorem witness {l : List I} {b : List J} {P : I → Prop} {Q : J → I → Prop}
    (cap : ∀ i ∈ l, P i → ∃ j ∈ b, Q j i) (positive : 0 < count l P) :
    ∃ j ∈ b, count l P ≤ b.length * count l (Q j) := by
  have upper : count l P ≤ total b (fun j => count l (Q j)) := by
    simp only [count_total]
    rw [total_flip b l (fun j i => yes (Q j i))]
    apply total_mono
    intro i hi
    by_cases pi : P i
    · obtain ⟨j,hj,e⟩ := cap _ hi pi
      rw [← count_total,show yes (P i) = 1 by simp [yes,pi]]
      have mem : j ∈ select b (fun j => Q j i) :=
        List.mem_filter.mpr ⟨hj,decide_eq_true e⟩
      exact List.length_pos_of_mem mem
    simp [yes,pi]
  have bp : 0 < b.length := by
    by_cases z : b = []
    · subst b; simp [total] at upper; omega
    exact List.length_pos_iff.mpr z
  obtain ⟨j,hj,big⟩ := maximum (fun j => count l (Q j)) bp
  exact ⟨_,hj,Nat.le_trans upper (total_le b _ _ big)⟩

theorem harvest {b : List J} {l : List I} (P : J → I → Prop)
    (pop : 0 < l.length) (pd : 0 < d) (limit : b.length ≤ d*n)
    (all : ∀ i ∈ l, n ≤ count b (fun j => P j i)) :
    n ≤ 2 * count b (fun j => l.length ≤ 2*d * count l (P j)) := by
  let good := fun j => l.length ≤ 2*d*count l (P j)
  have lower : l.length*n ≤ total b (fun j => count l (P j)) := by
    simp only [count_total]
    rw [total_flip b l (fun j i => yes (P j i)),← total_flat]
    exact total_mono _ (fun i hi => by simpa only [count_total] using all i hi)
  have upper : 2*d * total b (fun j => count l (P j)) ≤
      b.length*l.length + (2*d*l.length) * count b good := by
    rw [count_total b,← total_const,← total_const,← total_flat,← total_plus]
    apply total_mono
    intro j _
    by_cases hg : good j
    · rw [show yes (good j) = 1 by simp [yes,hg],Nat.mul_one]
      have k : count l (P j) ≤ l.length := List.filter_sublist.length_le
      have := Nat.mul_le_mul_left (2*d) k
      omega
    rw [show yes (good j) = 0 by simp [yes,hg],Nat.mul_zero]
    unfold good at hg
    omega
  have v := Nat.mul_le_mul_left (2*d) lower
  have bnd := Nat.mul_le_mul_right l.length limit
  change n ≤ 2 * count b good
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pd pop)
  grind

theorem HJ.collect (hj : HJ m (2*d)) (b : List J) (P : J → (hj.I → Letter m) → Prop)
    (pd : 0 < d) (pn : 0 < n) (limit : b.length ≤ d*n)
    (all : ∀ w ∈ hj.words, n ≤ count b (fun j => P j w)) :
    ∃ l ∈ hj.patterns, (∃ i, l i = none) ∧
      n ≤ 2 * hj.patterns.length * count b (fun j => ∀ a, P j (fill l a)) := by
  have wide := harvest P hj.pop pd limit all
  let valid := fun j => hj.words.length ≤ 2*d * count hj.words (P j)
  let proof := fun (l : Pattern hj.I m) j => (∃ i, l i = none) ∧ ∀ a, P j (fill l a)
  have some : 0 < count b valid := by unfold valid; omega
  obtain ⟨l,hl,many⟩ := witness (b:=hj.patterns) (Q:=proof)
    (fun j _ v => hj.take (P j) v) some
  have pos : 0 < count b (proof l) := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le some many)
  obtain ⟨j,hj'⟩ := List.exists_mem_of_length_pos pos
  have test := (select_in hj').2
  refine ⟨l,hl,test.1,?_⟩
  rw [Nat.mul_assoc]
  apply Nat.le_trans wide
  apply Nat.mul_le_mul_left
  exact Nat.le_trans many (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ v => v.2)))

end
end Array101.Abel

#print axioms Array101.Abel.HJ.collect