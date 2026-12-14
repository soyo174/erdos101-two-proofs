import AbelSelect101
/-! Tagged witnesses and the common-neighbor core. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol
variable {S U : List I} {T : List J} {R : I → J → Prop} {d : Nat}


def tags (S : List I) (f : I → List J) :=
  S.flatMap fun i => (f i).map fun j => (i,j)

@[simp] theorem tagged {f : I → List J} {z : I × J} :
    z ∈ tags S f ↔ z.1 ∈ S ∧ z.2 ∈ f z.1 := by cases z; simp [tags]

theorem tagsClean {f : I → List J} (nd : S.Nodup)
    (clean : ∀ i ∈ S, (f i).Nodup) : (tags S f).Nodup := by
  induction S with
  | nil => exact .nil
  | cons i S ih =>
    obtain ⟨hi,n⟩ := List.nodup_cons.mp nd
    change ((f i).map (fun j => (i,j)) ++ tags S f).Nodup
    refine List.nodup_append.mpr ⟨cleanMap (clean i (by simp)) (by simp),
      ih n (fun j h => clean j (by simp [h])),?_⟩
    intro z hz y hy eq
    subst y
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact hi (tagged.mp hy).1

theorem tagsRich {f : I → List J} (ok : ∀ i ∈ S, n ≤ d*(f i).length) :
    S.length*n ≤ d*(tags S f).length := by
  induction S with
  | nil => simp
  | cons i S ih =>
    change (S.length+1)*n ≤ d*((f i).map (fun j => (i,j)) ++ tags S f).length
    rw [List.length_append,List.length_map,Nat.mul_add,Nat.add_mul,Nat.one_mul,
      Nat.add_comm (S.length*n)]
    exact Nat.add_le_add (ok i (by simp)) (ih fun j h => ok j (by simp [h]))

def rim (S : List I) (R : I → I → Prop) :=
  select S fun x => 4*count S (R x) ≤ S.length

theorem rimRich {P : I → I → Prop} (pop : 0 < S.length)
    (thin : 16*mass S S P ≤ S.length*S.length) :
    S.length ≤ 2*(rim S P).length := by
  let cut := fun x => 4*count S (P x) ≤ S.length
  let B := select S (fun i => ¬cut i)
  have len : (rim S P).length + B.length = S.length := cntSplit S cut
  have high : B.length*S.length ≤ 4*mass S S P := by
    rw [← total_flat]
    unfold mass
    apply Nat.le_trans _ (Nat.mul_le_mul_left 4
      (total_sub (show B.Sublist S from List.filter_sublist) _))
    rw [← total_const]
    refine total_mono _ ?_
    intro i hi
    exact Nat.le_of_lt (Nat.lt_of_not_ge (select_in hi).2)
  have cap : 4 * B.length ≤ S.length :=
    Nat.le_of_mul_le_mul_right (show 4 * B.length * S.length ≤ S.length * S.length by
      rw [Nat.mul_assoc]; omega) pop
  omega

def bridge (S : List I) (R : I → I → Prop) (p q : I) :=
  select S fun u => ¬ R p u ∧ ¬ R q u

theorem bridgeRich {P : I → I → Prop} {x y : I} (hx : x ∈ rim S P) (hy : y ∈ rim S P) :
    S.length ≤ 2*(bridge S P x y).length := by
  have bound : S.length ≤
      count S (P x) + count S (P y) + count S (fun i => ¬P x i ∧ ¬P y i) := by
    rw [count_total,count_total,count_total,← total_plus,← total_plus]
    conv => lhs; rw [← Nat.mul_one S.length,← total_flat]
    refine total_mono S ?_
    intro i _
    unfold yes
    split <;> split <;> split <;> grind
  have a : 4*count S (P x) ≤ S.length := (select_in hx).2
  have b : 4*count S (P y) ≤ S.length := (select_in hy).2
  change S.length ≤ 2*count S (fun i => ¬P x i ∧ ¬P y i)
  omega

theorem canon (A B : List G) (f : G → G → G) :
    ∃ w : G → G × G, ∀ z, (∃ a ∈ A, ∃ b ∈ B, f a b = z) →
      (w z).1 ∈ A ∧ (w z).2 ∈ B ∧ f (w z).1 (w z).2 = z := by
  have aux : ∀ z, ∃ w : G × G, (∃ a ∈ A, ∃ b ∈ B, f a b = z) →
      w.1 ∈ A ∧ w.2 ∈ B ∧ f w.1 w.2 = z := by
    intro z
    by_cases h : ∃ a ∈ A, ∃ b ∈ B, f a b = z
    · obtain ⟨a,ha,b,hb,e⟩ := h
      exact ⟨(a,b),fun _ => ⟨ha,hb,e⟩⟩
    exact ⟨(0,0),fun y => False.elim (h y)⟩
  exact ⟨fun z => Classical.choose (aux z),fun z => Classical.choose_spec (aux z)⟩

end
end Array101.Abel

#print axioms Array101.Abel.rimRich
#print axioms Array101.Abel.bridgeRich