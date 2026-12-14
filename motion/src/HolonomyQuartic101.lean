import HolonomyRectangles101

/- Supersaturation by actual, distinct marked lines. The constants are
deliberately elementary and uniform over all possible C weights. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 1200000
variable {V E K α : Type} {r : Row V E} {s : List V} {t l : List E}
  {u i : V} {k n D : Nat}

theorem centered_limit (nd : t.Nodup) (gr : Ground r s t) (sa : PairWise r t r.A)
    (sub : l.Sublist t) (u : V) : frequency l r.A u ≤ s.length := by
  let P := select l (fun e => r.A e = u)
  have inj : (P.map r.C).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_
      (show P.Nodup from (nd.sublist sub).sublist List.filter_sublist)
    intro e f he hf ne eq
    obtain ⟨a,b⟩ := select_in he
    obtain ⟨c,d⟩ := select_in hf
    exact ne (sa _ (sub.subset a) _ (sub.subset c) (b.trans d.symm) eq)
  have m : P.map r.C ⊆ s := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (gr _ (sub.subset (select_in he).1)).2.2.1
  have z := inj.length_le_of_subset m
  rw [List.length_map] at z
  exact z

theorem partition (s : List V) (t : List E) (slot : E → V) (k : Nat)
    (gr : ∀ e ∈ t, slot e ∈ s) :
    k * t.length ≤ s.length^2 + k * count t (fun e => s.length ≤ k*frequency t slot (slot e)) := by
  let h := fun e => k*frequency t slot (slot e) < s.length
  let p := fun e => s.length ≤ k*frequency t slot (slot e)
  have card : t.length = count t h + count t p := by
    rw [count_total,count_total,← total_plus]
    have eq : (fun e => yes (h e) + yes (p e)) = (fun _ : E => 1) := by
      funext e
      unfold yes h p
      split <;> split <;> omega
    rw [eq,total_flat,Nat.mul_one]
  have bound : k*count t h ≤ s.length^2 := by
    rw [Nat.pow_two]
    exact occasional s t slot k s.length gr
  rw [card,Nat.mul_add]
  exact Nat.add_le_add_right bound _

def heavy (r : Row V E) (s : List V) (t : List E) (k : Nat) :=
  select t (fun p => s.length ≤ k*frequency t r.C (r.C p))

def hub (r : Row V E) (s : List V) (t : List E) (k : Nat) (u : V) :=
  s.length ≤ k * frequency (heavy r s t k) r.A u

theorem hub_mass (nd : t.Nodup) (gr : Ground r s t) (sa : PairWise r t r.A)
    (p : 0 < s.length) (dense : s.length^2 ≤ D*t.length) :
    2*s.length ≤ 4*D*count s (hub r s t (4*D)) := by
  let k := 4*D
  let H := heavy r s t k
  let hit := hub r s t k
  have sub : H.Sublist t := List.filter_sublist
  have inA : ∀ e ∈ H, r.A e ∈ s := fun e he => (gr e (sub.subset he)).1
  have hi : k*t.length ≤ s.length^2 + k*H.length :=
    partition s t r.C k (fun e he => (gr e he).2.2.1)
  let marked := fun e => hit (r.A e)
  have hj : k*H.length ≤ s.length^2 + k * count H marked :=
    partition s H r.A k inA
  have h0 := cover s H r.A marked inA
  have up : count H marked ≤ s.length * count s hit := by
    rw [count_total s hit,← total_const]
    refine Nat.le_trans h0 (total_mono s ?_)
    intro v _
    by_cases h : hit v
    · rw [show yes (hit v) = 1 by simp [yes,h],Nat.mul_one]
      exact Nat.le_trans (count_mono H (fun _ _ m => m.2)) (centered_limit nd gr sa sub v)
    · rw [show yes (hit v) = 0 by simp [yes,h],Nat.mul_zero]
      refine Nat.le_trans (count_mono (q:=fun _ => False) H ?_) (by simp [count])
      exact fun _ _ a => h (a.2 ▸ (show hit _ from a.1))
  have down : 4*s.length^2 ≤ k*t.length := by
    rw [show k = 4*D from rfl,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ dense
  have mid := Nat.mul_le_mul_left k up
  have tar : s.length*(2*s.length) ≤ s.length*(k*count s hit) := by
    rw [show s.length*(2*s.length) = 2*s.length^2 by grind,
      show s.length*(k*count s hit) = k*(s.length*count s hit) by grind]
    omega
  exact Nat.le_of_mul_le_mul_left tar p


theorem select_yes {l : List α} {p : α → Prop} {a : α} (m : a ∈ l) (h : p a) :
    a ∈ select l p :=
  List.mem_filter.mpr ⟨m,decide_eq_true h⟩

theorem fan_upper (nd : t.Nodup) (gr : Ground r s t) (sa : PairWise r t r.A)
    (sub : l.Sublist t) (core : ∀ p ∈ l, r.A p = u) :
    total l (fun p => frequency t r.C (r.C p)) ≤ s.length + count t (Spoke r t u) := by
  have swap : total l (fun p => frequency t r.C (r.C p)) =
      total t (fun e => count l (fun p => r.C e = r.C p)) := by
    simp only [frequency,count_total]
    exact total_flip l t (fun p e => yes (r.C e = r.C p))
  have upper : total t (fun e => count l (fun p => r.C e = r.C p)) ≤
      frequency t r.A u + count t (Spoke r t u) := by
    unfold frequency
    rw [count_total t,count_total t,← total_plus]
    refine total_mono t ?_
    intro e _
    let P := fun p => r.C e = r.C p
    let sites := select l P
    by_cases h : sites = []
    · change sites.length ≤ _
      rw [h]; exact Nat.zero_le _
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil sites h
    obtain ⟨m,c⟩ := select_in hp
    have sc := core p m
    have once : sites.length ≤ 1 := by
      have hnd : sites.Nodup := (nd.sublist sub).sublist List.filter_sublist
      refine hnd.length_le_of_subset (l₂:=[p]) ?_
      intro q hq
      obtain ⟨n,d⟩ := select_in hq
      exact List.mem_singleton.mpr (sa _ (sub.subset n) _ (sub.subset m)
        ((core q n).trans sc.symm) (d.symm.trans c))
    apply Nat.le_trans once
    by_cases oc : r.A e = u
    · simp [yes,oc]
    · have hs : Spoke r t u e := ⟨oc,p,sub.subset m,sc,c.symm⟩
      simp [yes,hs]
  rw [swap]
  exact Nat.le_trans upper (Nat.add_le_add_right (centered_limit nd gr sa (.refl _) u) _)

theorem fan_lower (nd : t.Nodup) (gr : Ground r s t) (sa : PairWise r t r.A)
    (hu : hub r s t k u) (big : 2*k^2 ≤ s.length) :
    s.length^2 ≤ 2*k^2 * count t (Spoke r t u) := by
  let H := heavy r s t k
  let P := select H (fun e => r.A e = u)
  have sub : P.Sublist t := List.filter_sublist.trans List.filter_sublist
  have cap := fan_upper (u:=u) nd gr sa sub fun e he => (select_in he).2
  have lo : s.length ≤ k * P.length := hu
  have totalCost : P.length*s.length ≤ k * total P (fun p => frequency t r.C (r.C p)) := by
    rw [← total_flat,← total_const]
    exact total_mono P fun e he => (select_in (select_in he).1).2
  have bound := Nat.le_trans (Nat.mul_le_mul_right s.length lo)
    (Nat.le_trans (show k*P.length*s.length ≤ k*(P.length*s.length) by rw [Nat.mul_assoc]; exact Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.le_trans totalCost (Nat.mul_le_mul_left _ cap))))
  have off := Nat.mul_le_mul_right s.length big
  rw [← Nat.mul_assoc,Nat.mul_add] at bound
  rw [Nat.pow_two,Nat.mul_assoc 2] at off
  rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc 2]
  omega


variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {x : V → K} {η : K}

def price (D : Nat) := 2*(4*D)^2

theorem quartic (gap : Gap r t x) (ep : 0 ≤ η)
    (D : Nat) (nd : t.Nodup) (ground : Ground r s t)
    (sa : PairWise r t r.A) (sb : PairWise r t r.B)
    (dense : s.length^2 ≤ D*t.length) (n : 0 < s.length) (big : price D ≤ s.length)
    (quiet : ∀ w : V → K, (∀ i, 0 < w i) →
      (8*price D)^3 * agreement r s t x w η ≤ s.length^4) :
    6*s.length^4 ≤ (4*D)*(8*price D)^2 * total s (rectangles r t x η) := by
  let m := (8*price D)^2
  let k := 4*D
  let hit := hub r s t k
  have freq : 2*s.length ≤ k*count s hit := hub_mass nd ground sa n dense
  have local_count (u : V) (hu : hit u) : 3*s.length^3 ≤ m * rectangles r t x η u := by
    let P := select t (Spoke r t u)
    have sub : P.Sublist t := List.filter_sublist
    exact rectangles_mass gap ep (price D) nd sub (fun _ a => (select_in a).2)
      ground sa sb (fan_lower nd ground sa hu big) n quiet
  have all : (3*s.length^3)*count s hit ≤ m * total s (rectangles r t x η) := by
    rw [count_total,← total_const,← total_const]
    refine total_mono s ?_
    intro u _
    by_cases h : hit u
    · rw [show yes (hit u) = 1 by simp [yes,h],Nat.mul_one]
      exact local_count u h
    · rw [show yes (hit u) = 0 by simp [yes,h],Nat.mul_zero]
      exact Nat.zero_le _
  calc
    6*s.length^4 = 3*s.length^3*(2*s.length) := by grind
    _ ≤ 3*s.length^3*(k*count s hit) := Nat.mul_le_mul_left _ freq
    _ = k*(3*s.length^3*count s hit) := by grind
    _ ≤ k*(m * total s (rectangles r t x η)) := Nat.mul_le_mul_left k all
    _ = _ := (Nat.mul_assoc _ _ _).symm

end
end Array101.Hol
#print axioms Array101.Hol.hub_mass
#print axioms Array101.Hol.fan_lower
#print axioms Array101.Hol.quartic
