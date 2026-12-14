import AbelPack101

/-! Integer-price version of the minimum-growth argument.
No division, ambient finiteness, or cardinality assumptions on C. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

structure Core (X C : List G) (k : Nat) : Prop where
  clean : X.Nodup
  small : (plus X C).length < k * X.length
  minimal : ∀ Y, Y.Sublist X → (plus X C).length + k * Y.length ≤
    (plus Y C).length + k * X.length

theorem core (nd : A.Nodup) (small : (plus A C).length < k*A.length) :
    ∃ X, X.Sublist A ∧ Core X C k := by
  suffices ∀ n : Nat, ∀ A : List G, A.length = n → A.Nodup →
      (plus A C).length < k*A.length → ∃ X, X.Sublist A ∧ Core X C k from
    this _ A rfl nd small
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hn nd small
    by_cases h : ∃ Y, Y.Sublist A ∧
        (plus Y C).length + k*A.length < (plus A C).length + k*Y.length
    · obtain ⟨Y,sub,cost⟩ := h
      have lt : Y.length < n := by
        by_cases h : A.length ≤ Y.length
        · have eq := sub.eq_of_length_le h; subst Y; omega
        omega
      obtain ⟨X,xs,xm⟩ := ih _ lt _ rfl (sub.nodup nd) (by omega)
      exact ⟨X,xs.trans sub,xm⟩
    refine ⟨A,List.Sublist.refl _,nd,small,?_⟩
    exact fun Y sub => Nat.le_of_not_lt (fun j => h ⟨Y,sub,j⟩)

def old (X A : List G) (p : G) := X.filter fun x => decide (x+p ∈ plus X A)
def fresh (X A : List G) (p : G) := X.filter fun x => decide (x+p ∉ plus X A)

theorem oldMem : h ∈ old X A p ↔ h ∈ X ∧ h+p ∈ plus X A := by simp [old]
theorem freshMem : h ∈ fresh X A p ↔ h ∈ X ∧ h+p ∉ plus X A := by simp [fresh]

theorem partition (l : List I) (f : I → Prop) [∀ i, Decidable (f i)] :
    (l.filter fun i => decide (f i)).length + (l.filter fun i => decide (¬ f i)).length
      = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : f a <;> simp only [List.filter_cons,List.length_cons] <;>
      simp only [h,not_true_eq_false,not_false_eq_true,decide_true,decide_false,Bool.false_eq_true,
        if_true,if_false,List.length_cons] <;> omega

theorem chargeOne (nd : X.Nodup) (A : List G) (p : G) :
    (plus X (p::A)).length + (old X A p).length =
      (plus X A).length + X.length := by
  let T := plus X A ++ (fresh X A p).map fun x => x+p
  have cleanT : T.Nodup := by
    refine List.nodup_append.mpr ⟨cleanPlus _ _,cleanMap (List.filter_sublist.nodup nd)
      (fun _ _ _ _ eq => (add_left_inj _).mp eq),?_⟩
    intro y hy z hz e
    subst z
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact (freshMem.mp hj).2 hy
  have eq : ∀ z, z ∈ T ↔ z ∈ plus X (p::A) := by
    intro z
    rw [show T = _ from rfl,List.mem_append,List.mem_map,mem_plus (B:=p::A)]
    constructor
    · rintro (h|⟨x,hx,rfl⟩)
      · obtain ⟨x,hx,y,hy,rfl⟩ := mem_plus.mp h
        exact ⟨_,hx,_,List.mem_cons_of_mem _ hy,rfl⟩
      exact ⟨_,(freshMem.mp hx).1,p,by simp,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      rcases List.mem_cons.mp hy with hj|hj
      · subst y
        by_cases got : x+p ∈ plus X A
        · exact .inl got
        exact .inr ⟨x,freshMem.mpr ⟨hx,got⟩,rfl⟩
      exact .inl (mem_plus.mpr ⟨_,hx,_,hj,rfl⟩)
  have lengthT : (plus X (p::A)).length = T.length :=
    Nat.le_antisymm ((cleanPlus _ _).length_le_of_subset fun z hz => (eq z).mpr hz)
      (cleanT.length_le_of_subset fun z hz => (eq z).mp hz)
  have both : (old X A p).length + (fresh X A p).length = X.length :=
    by simpa [old,fresh,decide_not] using partition X (fun x => x+p ∈ plus X A)
  rw [lengthT]
  simp only [T,List.length_append,List.length_map]
  omega

theorem Core.grow (m : Core X C k) (A : List G) :
    (plus (plus X C) A).length ≤ k * (plus X A).length := by
  induction A with
  | nil =>
    have emp : plus (plus X C) [] = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [mem_plus])
    rw [emp]; exact Nat.zero_le _
  | cons p A ih =>
    have sub : plus (old X A p) C ⊆ old (plus X C) A p := by
      intro z hz
      obtain ⟨x,hx,c,hc,rfl⟩ := mem_plus.mp hz
      obtain ⟨x0,y⟩ := oldMem.mp hx
      obtain ⟨u,hu,v,hv,eq⟩ := mem_plus.mp y
      exact oldMem.mpr ⟨mem_plus.mpr ⟨_,x0,_,hc,rfl⟩,
        mem_plus.mpr ⟨_,mem_plus.mpr ⟨_,hu,_,hc,rfl⟩,_,hv,by grind⟩⟩
    have u := (cleanPlus _ _).length_le_of_subset sub
    have v := m.minimal (old X A p) List.filter_sublist
    have left := chargeOne (cleanPlus X C) A p
    have right := congrArg (k * ·) (chargeOne m.clean A p)
    rw [Nat.mul_add,Nat.mul_add] at right
    omega

def times (C : List G) : Nat → List G
  | 0 => [0]
  | i+1 => plus C (times C i)

theorem Core.iterate (m : Core X C k) (i : Nat) :
    (plus X (times C i)).length ≤ k^i * X.length := by
  induction i with
  | zero =>
    have sub : plus X (times C 0) ⊆ X := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_plus.mp hz
      simp [times] at hy
      rw [hy,add_zero]
      exact hx
    simpa using (cleanPlus _ _).length_le_of_subset sub
  | succ i ih =>
    have sub : plus X (times C (i+1)) ⊆ plus (plus X C) (times C i) := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_plus.mp hz
      obtain ⟨c,hc,t,ht,rfl⟩ := mem_plus.mp hy
      exact mem_plus.mpr ⟨_,mem_plus.mpr ⟨_,hx,_,hc,rfl⟩,_,ht,add_assoc _ _ _⟩
    apply Nat.le_trans ((cleanPlus _ _).length_le_of_subset sub)
    apply Nat.le_trans (m.grow _)
    rw [Nat.pow_succ,Nat.mul_comm (k^i),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem container (nd : A.Nodup) (small : (plus A C).length < k*A.length) (i j : Nat) :
    (diff (times C i) (times C j)).length ≤ k^(i+j) * A.length := by
  obtain ⟨X,xs,m⟩ := core nd small
  have xp : 0 < X.length := by
    have := m.small
    by_cases h : X.length = 0
    · rw [h,Nat.mul_zero] at this; omega
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left (k^(i+j)) xs.length_le)
  apply Nat.le_of_mul_le_mul_right _ xp
  apply Nat.le_trans (triangle _ _ m.clean)
  apply Nat.le_trans (Nat.mul_le_mul (m.iterate i) (m.iterate j))
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by grind)

end
end Array101.Abel

#print axioms Array101.Abel.container