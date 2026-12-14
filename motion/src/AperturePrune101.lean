import ApertureTangents101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open CapVal101 CapViewAD101 
open CapAD101 (Quad)
variable {s : List V} {t : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f : Quad V} {L : Nat}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prune (g : FrameGraph s t (point x y)) (l : Nat) :
    ∃ r : List V, ∃ m : List (Quad V), r.Sublist s ∧ m.Sublist t ∧
      FrameGraph r m (point x y) ∧ t.length ≤ m.length+l*s.length ∧
      ∀ i ∈ r, l ≤ (pencil m i).length := by
  suffices h : ∀ n : Nat, ∀ s : List V, ∀ t, s.length ≤ n → FrameGraph s t (point x y) →
      ∃ r : List V, ∃ m : List (Quad V), r.Sublist s ∧ m.Sublist t ∧
        FrameGraph r m (point x y) ∧ t.length ≤ m.length+l*s.length ∧
        ∀ i ∈ r, l ≤ (pencil m i).length from h _ _ _ (Nat.le_refl _) g
  intro n
  induction n with
  | zero =>
    intro s t hs g
    exact ⟨s,t,List.Sublist.refl _,List.Sublist.refl _,g,by omega,fun i h =>
      by have := List.length_pos_of_mem h;omega⟩
  | succ n ih =>
    intro s t hs g
    by_cases ok : ∃ i ∈ s, (pencil t i).length < l
    · obtain ⟨i,hi,small⟩ := ok
      let r := Net.part s (fun j => ¬j=i)
      let m := Net.part t (fun e => ¬ attends e i)
      have sr : r.Sublist s := List.filter_sublist
      have sm : m.Sublist t := List.filter_sublist
      have less : r.length+1 ≤ s.length := by
        have z := Net.balance s (fun j => j=i)
        have y := List.length_pos_of_mem (Net.mem.mpr ⟨hi,show i=i from rfl⟩ :
          i ∈ Net.part s (fun j => j=i))
        unfold r;omega
      have graph := g.restrict sr sm (by
        intro e he
        obtain ⟨k,neq⟩ := Net.mem.mp he
        have f := g.g.vertices e k
        simp only [r,Net.mem]
        unfold attends at neq
        grind)
      obtain ⟨a,b,ia,j,q,x,p⟩ := ih r m (by omega) graph
      have cost : (pencil t i).length+m.length=t.length :=
        Net.balance t (fun e => attends e i)
      have lm := Nat.mul_le_mul_left l less
      rw [Nat.mul_add,Nat.mul_one] at lm
      exact ⟨a,b,ia.trans sr,j.trans sm,q,by omega,p⟩
    · refine ⟨s,t,List.Sublist.refl _,List.Sublist.refl _,g,by omega,?_⟩
      intro i hi
      exact Nat.le_of_not_gt fun h => ok ⟨i,hi,h⟩

theorem ratio {n B q g : Nat} (p : 0 < B) (large : 4*B ≤ n)
    (den : n^2 ≤ B*q) (cheap : q ≤ g+2*(n/(4*B))*n) :
    0 < n/(4*B) ∧ n ≤ 8*B*(n/(4*B)) ∧ n^2 ≤ 2*B*g := by
  have bp : 0 < 4*B := by omega
  have lp := Nat.div_pos large bp
  have a := Nat.mod_add_div n (4*B)
  have b := Nat.mod_lt n bp
  have l1 := Nat.mul_le_mul_left (4*B) (show 1 ≤ n/(4*B) by omega)
  have l2 : 4*B*(n/(4*B)) ≤ n := by omega
  have step := Nat.mul_le_mul_right n l2
  have bill := Nat.mul_le_mul_left B cheap
  have h : 2*(B*(2*(n/(4*B))*n)) = 4*B*(n/(4*B))*n := by grind
  have hr : 8*B*(n/(4*B)) = 2*(4*B*(n/(4*B))) := by grind
  rw [Nat.mul_add] at bill
  rw [Nat.pow_two] at den ⊢
  rw [Nat.mul_one] at l1
  rw [hr, Nat.mul_assoc 2 B g]
  omega

theorem cast_le {n r : Nat} (h : n ≤ r) : (n:K) ≤ (r:K) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
  rw [hj,Semiring.natCast_add]
  have : 0 ≤ (j:K) := by grind
  grind

theorem main_ratio {n B d r : Nat} (dpos : 0 < d) (nh : n ≤ 8*B*d)
    (h : (r:K)*d ≤ 512*(n:K)) : r ≤ 4096*B := by
  apply Nat.le_of_not_gt
  intro high
  have t := cast_le (K:=K) (show 4096*B+1 ≤ r by omega)
  have c := cast_le (K:=K) nh
  have p := cast_le (K:=K) (show 1 ≤ d by omega)
  have z := OrderedRing.mul_le_mul_of_nonneg_right t (show 0 ≤ (d:K) by grind)
  grind


omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- The same pruned system retains the original label and mark orders and
the actual no-five witness. -/
theorem cut {B : Nat} (p : 0 < B) (large : 4*B ≤ s.length)
    (big : s.length^2 ≤ B*t.length) (g : FrameGraph s t (point x y))
    (thin : ThinLines s (point x y)) (sh : Net.Shines t x y Z) (sep : Gap Net.dots t x) :
    ∃ r : List V, ∃ m : List (Quad V), r.Sublist s ∧ m.Sublist t ∧
      FrameGraph r m (point x y) ∧ ThinLines r (point x y) ∧
      Net.Shines m x y Z ∧ Gap Net.dots m x ∧
      0 < s.length/(4*B) ∧ s.length ≤ 8*B*(s.length/(4*B)) ∧ s.length^2 ≤ 2*B*m.length ∧
      ∀ i ∈ r, 2*(s.length/(4*B)) ≤ (pencil m i).length := by
  obtain ⟨r,m,hr,hm,k,c,d⟩ := prune g (2*(s.length/(4*B)))
  obtain ⟨l,a,b⟩ := ratio p large big c
  refine ⟨r,m,hr,hm,k,?_,fun _ h => sh _ (hm.subset h),
    fun _ h _ j => sep _ (hm.subset h) _ (hm.subset j),l,a,b,d⟩
  intro i hi j hj ne
  exact Nat.le_trans (CapAD101.mass_subset k.nv (fun _ h => hr.subset h) _)
    (thin _ (hr.subset hi) _ (hr.subset hj) ne)

end
end Aperture101.Variation
