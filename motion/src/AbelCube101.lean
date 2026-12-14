import AbelGrowth101

/-! Binary subcubes of prescribed dimension and without a vanishing
nonempty subword. This handles abelian groups of arbitrary exponent. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}


theorem flatCap {l : List I} {f : I → List J} {c : Nat}
    (cap : ∀ i ∈ l, c * (f i).length ≤ n) :
    c * (l.flatMap f).length ≤ l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.add_mul,
      Nat.one_mul,Nat.add_comm (l.length*n)]
    exact Nat.add_le_add (cap a (by simp)) (ih fun i hi => cap _ (by simp [hi]))

def overlap (A : List G) (h : G) :=
  A.filter fun a => decide (a+h ∈ A)

@[simp] theorem inOverlap : p ∈ overlap A h ↔ p ∈ A ∧ p+h ∈ A := by simp [overlap]

private theorem save {d w c a y : Nat}
    (p : 0 < n) (pk : 0 < k) (size : n ≤ d*a) (boxA : a ≤ n)
    (small : 2*d^2*w < n)
    (e : a*a ≤ w*a+y) (rate : c*y ≤ k*n*n) (cc : c = 2*d^2*k) : False := by
  subst c
  have mid : 2*d^2*y ≤ n*n := Nat.le_of_mul_le_mul_left
    (show k * (2*d^2*y) ≤ k*(n*n) from by grind) pk
  have low := Nat.mul_le_mul size size
  have bad := Nat.mul_lt_mul_of_pos_right small p
  have part := Nat.mul_le_mul_left (2*d^2*w) boxA
  have high := Nat.mul_le_mul_left (2*d^2) e
  grind

theorem oneDir (F : List G) {d : Nat} (nd : A.Nodup) (boxA : A.length ≤ n)
    (size : n ≤ d*A.length) (bound : (diff A A).length ≤ k*n) (pk : 0 < k)
    (big : 2*d^2*F.length < n) :
    ∃ h, h ∉ F ∧ n ≤ 2*d^2*k * (overlap A h).length := by
  by_cases yes : ∃ h, h ∉ F ∧ n ≤ 2*d^2*k * (overlap A h).length
  · exact yes
  let pack := fun h : G =>
    if h ∈ F then [] else (overlap A h).map fun a => (h,a)
  let pay := (diff A A).flatMap pack
  have narrow : 2*d^2*k*pay.length ≤ k*n*n := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right n bound)
    apply flatCap
    intro h _
    by_cases hh : h ∈ F
    · simp [pack,hh]
    rw [show pack h = _ from if_neg hh,List.length_map]
    exact Nat.le_of_lt (Nat.lt_of_not_ge (fun r => yes ⟨h,hh,r⟩))
  have bill : (box A A).length ≤ (box F A ++ pay).length := by
    apply charge (f:=fun z : G × G => (z.1-z.2,z.2)) (cleanBox nd nd)
    · intro z hz
      obtain ⟨l,r⟩ := mem_box.mp hz
      apply List.mem_append.mpr
      by_cases hh : z.1-z.2 ∈ F
      · exact .inl (mem_box.mpr ⟨hh,r⟩)
      right
      refine List.mem_flatMap.mpr ⟨z.1-z.2,mem_diff.mpr ⟨_,l,_,r,rfl⟩,?_⟩
      rw [show pack (z.1-z.2) = _ from if_neg hh]
      exact List.mem_map.mpr ⟨z.2,inOverlap.mpr ⟨r,by rw [show z.2 + (z.1-z.2) = z.1 by grind]; exact l⟩,rfl⟩
    · intro i _ j _ eq
      simp only [Prod.mk.injEq] at eq
      apply Prod.ext <;> grind
  rw [box_length,List.length_append,box_length] at bill
  exact False.elim (save (by omega) pk size boxA big bill narrow rfl)

def threshold (k : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | j+1,d,m => 2*d^2*m + threshold k j (2*d^2*k) (2*m)

structure Cube (A F W : List G) (z : G) : Prop where
  ins : ∀ U : List G, U.Sublist W → z+U.sum ∈ A
  safe : ∀ U : List G, U.Sublist W → U ≠ [] → U.sum ∉ F

theorem cube (j : Nat) (pk : 0 < k) (F : List G) {d : Nat} (nd : A.Nodup)
    (boxA : A.length ≤ n) (size : n ≤ d*A.length) (bound : (diff A A).length ≤ k*n)
    (big : threshold k j d F.length < n) :
    ∃ W : List G, W.length = j ∧ ∃ z, Cube A F W z := by
  induction j generalizing F A d with
  | zero =>
    rw [threshold] at big
    have pos : 0 < A.length := by
      by_cases h : A.length = 0
      · rw [h,Nat.mul_zero] at size; omega
      omega
    obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos pos
    refine ⟨[],rfl,z,?_,?_⟩
    · intro U sub
      have hu : U = [] := sub.eq_of_length_le (Nat.zero_le _)
      rw [hu,List.sum_nil,add_zero]
      exact hz
    exact fun _ sub ne => False.elim (ne (sub.eq_of_length_le (Nat.zero_le _)))
  | succ j ih =>
    rw [threshold] at big
    obtain ⟨h,hf,wide⟩ := oneDir F nd boxA size bound pk (by omega)
    let F' := F ++ F.map (fun z => z-h)
    have span : F'.length = 2*F.length := by simp [F',Nat.two_mul]
    have sub : (overlap A h).Sublist A := List.filter_sublist
    have cov : diff (overlap A h) (overlap A h) ⊆ diff A A := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hx
      exact mem_diff.mpr ⟨_,sub.subset ha,_,sub.subset hb,rfl⟩
    obtain ⟨W,w,z,u⟩ := ih F' (sub.nodup nd) (Nat.le_trans sub.length_le boxA) wide
      (Nat.le_trans ((cleanDiff _ _).length_le_of_subset cov) bound)
      (by rw [span]; omega)
    refine ⟨h::W,by simp [w],z,?_,?_⟩
    · intro T ht
      rcases List.sublist_cons_iff.mp ht with e|⟨U,rfl,e⟩
      · exact (inOverlap.mp (u.ins _ e)).1
      rw [List.sum_cons,show z + (h + U.sum) = z + U.sum + h by grind]
      exact (inOverlap.mp (u.ins _ e)).2
    · intro T ht ne tt
      rcases List.sublist_cons_iff.mp ht with e|⟨U,rfl,e⟩
      · exact u.safe _ e ne (List.mem_append.mpr (.inl tt))
      rw [List.sum_cons] at tt
      by_cases emp : U = []
      · rw [emp,List.sum_nil,add_zero] at tt; exact hf tt
      exact u.safe _ e emp (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨_,tt,by grind⟩)))

end
end Array101.Abel

#print axioms Array101.Abel.cube