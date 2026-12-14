import HolonomyAgreement101
namespace Array101.Hol
open Lean.Grind Classical Aperture101
set_option maxHeartbeats 1400000
noncomputable section
variable {V E K α : Type} {r : Row V E} {s : List V} {t l : List E}

theorem total_mono (l : List α) {f g : α → Nat} (cmp : ∀ a ∈ l, f a ≤ g a) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change f a + total l f ≤ g a + total l g
    exact Nat.add_le_add (cmp _ (by simp)) (ih fun i h => cmp _ (by simp [h]))

theorem total_plus (l : List α) (f g : α → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [total] at *; omega

theorem total_flat (l : List α) (n : Nat) : total l (fun _ => n) = l.length*n := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    change n + total l (fun _ => n) = (l.length+1)*n
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem count_mono {p q : α → Prop} (l : List α) (cmp : ∀ a ∈ l, p a → q a) :
    count l p ≤ count l q := by
  rw [count_total,count_total]
  refine total_mono l ?_
  intro i h
  have := cmp i h
  unfold yes
  split <;> split <;> grind

theorem cover (s : List V) (l : List E) (slot : E → V) (p : E → Prop)
    (gr : ∀ e ∈ l, slot e ∈ s) :
    count l p ≤ total s (fun u => count l fun e => p e ∧ slot e = u) := by
  rw [count_total]
  have eq : total s (fun u => count l fun e => p e ∧ slot e = u) =
      total l (fun e => total s fun u => yes (p e ∧ slot e = u)) := by
    simp only [count_total]
    exact total_flip s l (fun u e => yes (p e ∧ slot e = u))
  rw [eq]
  refine total_mono _ ?_
  intro e he
  by_cases pe : p e
  · rw [← count_total]
    have ok : slot e ∈ select s (fun u => p e ∧ slot e = u) := by
      apply List.mem_filter.mpr
      exact ⟨gr _ he, by simp [pe]⟩
    rw [show yes (p e) = 1 by simp [yes,pe]]
    exact List.length_pos_of_mem ok
  · simp [yes,pe]

def frequency (l : List E) (slot : E → V) (u : V) := count l (fun e => slot e = u)

theorem occasional (s : List V) (l : List E) (slot : E → V) (k b : Nat)
    (gr : ∀ e ∈ l, slot e ∈ s) :
    k * count l (fun e => k * frequency l slot (slot e) < b) ≤ s.length*b := by
  let p := fun e => k * frequency l slot (slot e) < b
  have hh := Nat.mul_le_mul_left k (cover s l slot p gr)
  rw [← total_const] at hh
  refine Nat.le_trans hh (total_le _ _ _ ?_)
  intro u _
  by_cases low : k * frequency l slot u < b
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _ (fun _ _ h => h.2))) (Nat.le_of_lt low)
  · have eq : count l (fun e => p e ∧ slot e = u) = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine Nat.le_trans (count_mono (q:=fun _ => False) l ?_) ?_
      · intro e _ h
        have l := h.1
        unfold p at l
        rw [h.2] at l
        exact low l
      · simp [count]
    rw [eq,Nat.mul_zero]
    exact Nat.zero_le _


theorem one_bound {k n a b x y p q : Nat} (fx : a ≤ x+p) (fy : b ≤ y+q) :
    n^2 ≤ k^2*(x*y) + k*n*(p+q) +
      n^2*yes (k*a < 2*n) + n^2*yes (k*b < 2*n) := by
  by_cases rx : k*a < 2*n
  · simp only [yes,if_pos rx,Nat.mul_one]; omega
  by_cases ry : k*b < 2*n
  · simp only [yes,if_pos ry,Nat.mul_one]; omega
  by_cases fail : n ≤ k*(p+q)
  · have add := Nat.mul_le_mul_left n fail
    rw [Nat.pow_two,show k*n*(p+q) = n*(k*(p+q)) by grind]
    omega
  have ex := Nat.mul_le_mul_left k fx
  have ey := Nat.mul_le_mul_left k fy
  rw [Nat.mul_add] at ex ey fail
  have nn := Nat.mul_le_mul (show n ≤ k*x by omega) (show n ≤ k*y by omega)
  rw [Nat.pow_two,show k^2*(x*y) = k*x*(k*y) by grind]
  omega

theorem many_bad (s : List V) (l : List E) (a b : E → V)
    (x y p q : E → Nat) (D : Nat)
    (dense : s.length^2 ≤ D*l.length) (hn : 0 < s.length)
    (ma : ∀ e ∈ l, a e ∈ s) (mb : ∀ e ∈ l, b e ∈ s)
    (fx : ∀ e ∈ l, frequency l a (a e) ≤ x e + p e)
    (fy : ∀ e ∈ l, frequency l b (b e) ≤ y e + q e)
    (scarce : (8*D)^3 * total l (fun e => x e * y e) ≤ s.length^4) :
    3*s.length^3 ≤ (8*D)^2 * total l (fun e => p e + q e) := by
  let k := 8*D
  let n := s.length
  let low := fun (f : E → V) (e : E) => k * frequency l f (f e) < 2*n
  have upper : total l (fun _ => n^2) ≤
      total l (fun e => k^2*(x e*y e) + k*n*(p e+q e) +
       n^2*yes (low a e) + n^2*yes (low b e)) :=
    total_mono l fun e he => one_bound (fx e he) (fy e he)
  rw [total_flat,total_plus,total_plus,total_plus,total_const,total_const,total_const,
    total_const,← count_total,← count_total] at upper
  have u := Nat.mul_le_mul_left k upper
  have ca : k*count l (low a) ≤ n*(2*n) := occasional s l a k (2*n) ma
  have cb : k*count l (low b) ≤ n*(2*n) := occasional s l b k (2*n) mb
  have sa := Nat.mul_le_mul_left (n^2) ca
  have sb := Nat.mul_le_mul_left (n^2) cb
  have base : n^2 ≤ D*l.length := dense
  have minimum := Nat.mul_le_mul_left (8*n^2) base
  have start : 8*n^4 ≤ k*(l.length*n^2) := by
    rw [show 8*n^4 = 8*n^2*n^2 by grind,show k*(l.length*n^2) = 8*n^2*(D*l.length) by unfold k; grind]
    exact minimum
  have pay : k^3 * total l (fun e => x e*y e) ≤ n^4 := scarce
  have all := Nat.le_trans start u
  let B := total l (fun e => p e+q e)
  have goal : n*(3*n^3) ≤ n*(k^2*B) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,
      show k*(k^2*total l (fun e => x e*y e)) = k^3*total l (fun e => x e*y e) by grind,
      show k*(k*n*total l (fun e => p e+q e)) = n*(k^2*B) by unfold B; grind,
      show k*(n^2*count l (low a)) = n^2*(k*count l (low a)) by grind,
      show k*(n^2*count l (low b)) = n^2*(k*count l (low b)) by grind] at all
    rw [show n^2*(n*(2*n))=2*n^4 by grind] at sa sb
    rw [show n*(3*n^3)=3*n^4 by grind]
    omega
  exact Nat.le_of_mul_le_mul_left goal hn


theorem total_sub (sub : l.Sublist t) (f : E → Nat) : total l f ≤ total t f := by
  induction sub with
  | slnil => exact Nat.zero_le _
  | cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  | cons_cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {x w : V → K} {η : K}

def Far (r : Row V E) (x w : V → K) (η : K)
    (slot : E → V) (e f : E) :=
  slot e = slot f ∧
    ¬Close η (report r x w (slot e) e) (report r x w (slot e) f)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem competitors (x w : V → K) (η : K) (slot : E → V) (e : E)
    (nd : t.Nodup) (sub : l.Sublist t) (ground : Ground r s t)
    (simple : PairWise r t slot) :
    frequency l slot (slot e) ≤
      count s (visit r t x w η slot e) + count l (Far r x w η slot e) := by
  let H := fun f => slot f = slot e ∧
    Close η (report r x w (slot e) e) (report r x w (slot e) f)
  have split : frequency l slot (slot e) ≤ count l H + count l (Far r x w η slot e) := by
    unfold frequency
    rw [count_total,count_total,count_total,← total_plus]
    refine total_mono _ ?_
    intro i _
    unfold H Far yes
    split <;> split <;> split <;> grind
  apply Nat.le_trans split
  apply Nat.add_le_add_right
  have inj : ((select l H).map r.C).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_
      (show (select l H).Nodup from (nd.sublist sub).sublist List.filter_sublist)
    intro i j hi hj ne eq
    obtain ⟨a,b,_⟩ := select_in hi
    obtain ⟨c,d,_⟩ := select_in hj
    exact ne (simple _ (sub.subset a) _ (sub.subset c) (b.trans d.symm) eq)
  have inside : (select l H).map r.C ⊆ select s (visit r t x w η slot e) := by
    intro i hi
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,b,c⟩ := select_in hf
    let prop := visit r t x w η slot e
    have ok : prop (r.C f) := ⟨f,sub.subset a,b,rfl,c⟩
    apply List.mem_filter.mpr
    exact ⟨(ground _ (sub.subset a)).2.2.1,decide_eq_true ok⟩
  have len := inj.length_le_of_subset inside
  rw [List.length_map] at len
  exact len

def separated (r : Row V E) (l : List E) (x w : V → K) (η : K) :=
  total l fun e => count l (Far r x w η r.A e) + count l (Far r x w η r.B e)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem separated_mass (D : Nat) (nd : t.Nodup) (sub : l.Sublist t)
    (ground : Ground r s t) (sa : PairWise r t r.A) (sb : PairWise r t r.B)
    (dense : s.length^2 ≤ D*l.length) (hn : 0 < s.length)
    (quiet : (8*D)^3 * agreement r s t x w η ≤ s.length^4) :
    3*s.length^3 ≤ (8*D)^2 * separated r l x w η := by
  refine many_bad s l r.A r.B (fun e => count s (visit r t x w η r.A e))
    (fun e => count s (visit r t x w η r.B e)) (fun e => count l (Far r x w η r.A e))
    (fun e => count l (Far r x w η r.B e)) D dense hn
    (fun e he => (ground e (sub.subset he)).1)
    (fun e he => (ground e (sub.subset he)).2.1)
    (fun e _ => competitors x w η r.A e nd sub ground sa)
    (fun e _ => competitors x w η r.B e nd sub ground sb) ?_
  exact Nat.le_trans (Nat.mul_le_mul_left _ (total_sub sub _)) quiet

end
end Array101.Hol
#print axioms Array101.Hol.many_bad
#print axioms Array101.Hol.competitors
#print axioms Array101.Hol.separated_mass
