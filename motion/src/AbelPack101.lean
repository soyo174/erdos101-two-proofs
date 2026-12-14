import Std
/-! A finite abelian sumset toolkit on lists; all estimates use lengths
of duplicate-free carriers except for explicitly overcounting lists. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

def tidy : List I → List I
  | [] => []
  | a::l => if a ∈ l then tidy l else a::tidy l

@[simp] theorem mem_tidy {a : I} {l : List I} : a ∈ tidy l ↔ a ∈ l := by
  induction l with
  | nil => simp [tidy]
  | cons b l ih =>
    rw [tidy]
    by_cases h : b ∈ l
    · rw [if_pos h,ih,List.mem_cons]; grind
    rw [if_neg h,List.mem_cons,List.mem_cons,ih]

theorem clean (l : List I) : (tidy l).Nodup := by
  induction l with
  | nil => simp [tidy]
  | cons a l ih =>
    rw [tidy]; split
    · exact ih
    rw [List.nodup_cons,mem_tidy]
    exact ⟨by assumption,ih⟩

theorem shorter (l : List I) : (tidy l).length ≤ l.length :=
  (clean l).length_le_of_subset fun _ h => mem_tidy.mp h

theorem cleanMap {l : List I} {f : I → J} (nd : l.Nodup)
    (unique : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd.2 (fun i hi j hj => unique i (by simp [hi]) j (by simp [hj]))⟩
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    have := unique j (by simp [hj]) a (by simp) eq
    exact nd.1 (this ▸ hj)

theorem charge {l : List I} {m : List J} {f : I → J} (nd : l.Nodup)
    (pay : ∀ i ∈ l, f i ∈ m) (unique : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) :
    l.length ≤ m.length := by
  rw [← List.length_map (f:=f) (as:=l)]
  apply (cleanMap nd unique).length_le_of_subset
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact pay x hx

def box (l : List I) (m : List J) : List (I×J) :=
  l.flatMap fun i => m.map fun j => (i,j)

@[simp] theorem mem_box {l : List I} {m : List J} {z : I × J} :
    z ∈ box l m ↔ z.1 ∈ l ∧ z.2 ∈ m := by cases z; simp [box]

@[simp] theorem box_length (l : List I) (m : List J) :
    (box l m).length = l.length*m.length := by
  induction l with
  | nil => simp [box]
  | cons a l ih =>
    rw [show box (a::l) m = m.map (fun j => (a,j)) ++ box l m from rfl,
      List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem cleanBox {l : List I} {m : List J} (nd : l.Nodup) (md : m.Nodup) :
    (box l m).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [show box (a::l) m = m.map (fun j => (a,j)) ++ box l m from rfl,List.nodup_append]
    refine ⟨cleanMap md (by simp),ih nd.2,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact nd.1 (mem_box.mp hy).1

def plus (A B : List G) := tidy ((box A B).map fun z => z.1 + z.2)
def diff (A B : List G) := tidy ((box A B).map fun z => z.1 - z.2)

theorem mem_plus : h ∈ plus A B ↔ ∃ a ∈ A, ∃ b ∈ B, a+b=h := by
  simp [plus, List.mem_map, Prod.exists]
  grind

theorem mem_diff : h ∈ diff A B ↔ ∃ a ∈ A, ∃ b ∈ B, a-b=h := by
  simp [diff, List.mem_map, Prod.exists]
  grind

theorem cleanPlus (A B : List G) : (plus A B).Nodup := clean _
theorem cleanDiff (A B : List G) : (diff A B).Nodup := clean _

/-- The triangle bound via canonical witnesses of differences.
X counts distinct intermediary labels, A and B are arbitrary. -/
theorem triangle (A B : List G) (nd : X.Nodup) :
    (diff A B).length * X.length ≤ (plus X A).length * (plus X B).length := by
  have fixpair : ∀ d : G, ∃ z : G × G, d ∈ diff A B →
      z.1 ∈ A ∧ z.2 ∈ B ∧ z.1-z.2=d := by
    intro d
    by_cases h : d ∈ diff A B
    · obtain ⟨a,ha,b,hb,hh⟩ := mem_diff.mp h; exact ⟨(a,b),fun _ => ⟨ha,hb,hh⟩⟩
    exact ⟨(0,0),fun m => False.elim (h m)⟩
  let w := fun d => Classical.choose (fixpair d)
  have good : ∀ d ∈ diff A B, (w d).1 ∈ A ∧ (w d).2 ∈ B ∧ (w d).1-(w d).2=d :=
    fun d => Classical.choose_spec (fixpair d)
  let fee := fun z : G × G => (z.2 + (w z.1).1,z.2 + (w z.1).2)
  rw [← box_length,← box_length]
  apply charge (f:=fee) (cleanBox (cleanDiff _ _) nd)
  · intro z hz
    obtain ⟨hd,hx⟩ := mem_box.mp hz
    obtain ⟨ha,hb,_⟩ := good _ hd
    exact mem_box.mpr ⟨mem_plus.mpr ⟨_,hx,_,ha,rfl⟩,mem_plus.mpr ⟨_,hx,_,hb,rfl⟩⟩
  · intro z hz y hy eq
    have H := (good _ (mem_box.mp hz).1).2.2
    have K := (good _ (mem_box.mp hy).1).2.2
    simp only [fee,Prod.mk.injEq] at eq
    have a : z.1 = y.1 := by grind
    exact Prod.ext a ((add_left_inj _).mp (by rw [a] at eq; exact eq.1))

end
end Array101.Abel

#print axioms Array101.Abel.triangle