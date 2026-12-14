import ApertureLever101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {s : List V} {u : V → List E} {L : Nat}

theorem times_two {n : Nat} (h : n ≤ 4) : (2:K)^n ≤ 16 := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> grind

theorem half {S : Type} {A : S → Prop} (cp : Supremum K) (p q : S → K)
    (witness : ∃ s, A s)
    (pos : ∀ w, A w → 0 < p w ∧ 0 < q w)
    (C : K) (bound : ∀ w, A w → p w ≤ C * q w) :
    ∃ w, A w ∧ ∀ v, A v → p v * q w < 2 * p w * q v := by
  let P := fun x : K => ∃ w, A w ∧ x=p w/q w
  obtain ⟨t,ht⟩ := witness
  have r (w) (hw : A w) : P (p w/q w) := ⟨w,hw,rfl⟩
  have ub : ∀ x, P x → x ≤ C := by
    rintro _ ⟨w,hw,rfl⟩
    apply drop_right (pos w hw).2
    rw [div_ok (pos w hw).2]
    exact bound _ hw
  obtain ⟨x,max_,min_⟩ := cp P ⟨_,r t ht⟩ ⟨C,ub⟩
  have xp := div_positive (pos t ht).1 (pos t ht).2
  have xp' := max_ _ (r t ht)
  have ex : ∃ w, A w ∧ x < 2*(p w/q w) := by
    apply Classical.byContradiction
    intro no
    have := min_ (x/2) (by
      rintro _ ⟨w,hw,rfl⟩
      have : ¬x < 2*(p w/q w) := fun e => no ⟨w,hw,e⟩
      grind)
    grind
  obtain ⟨w,hw,hx⟩ := ex
  refine ⟨w,hw,fun v hv => ?_⟩
  have pv := (pos v hv).2
  have pw := (pos w hw).2
  have lg := max_ _ (r v hv)
  have z := OrderedRing.mul_lt_mul_of_pos_right (show p v / q v < 2*(p w / q w) by grind)
    (OrderedRing.mul_pos pv pw)
  rw [←Semiring.mul_assoc,div_ok pv] at z
  rwa [show 2*(p w/q w)*(q v*q w)=2*p w*q v by
    rw [show 2*(p w/q w)*(q v*q w)=2*((p w/q w)*q w)*q v by grind,div_ok pw]] at z

structure Targets (s : List V) (u : V → List E) (L : Nat) (p : V → (E → K) → K) : Prop where
  distinct : ∀ i ∈ s, (u i).Nodup
  four : ∀ e, (Net.part s (fun i => e ∈ u i)).length ≤ 4
  pos : ∀ w, Allowed w → ∀ i ∈ s, 0 < p i w
  bounded : ∀ i ∈ s, ∃ C : K, 0 < C ∧ ∀ w, Allowed w → vol (u i) w ≤ C*(p i w)^L
  reduce : ∀ w, Allowed w → ∀ i ∈ s, ∀ e, p i (slash w e) ≤ p i w

theorem Targets.bridge {p : V → (E → K) → K} (h : Targets s u L p)
    (cp : Supremum K) :
    ∃ w : E → K, Allowed w ∧ ∀ i ∈ s, ∀ e, (L:K) * (2*(p i w - p i (slash w e))) ≤ 64*p i w := by
  have ex (i : V) : ∃ C : K, 0 < C ∧ (i ∈ s → ∀ w, Allowed w → vol (u i) w ≤ C*(p i w)^L) := by
    by_cases hi : i ∈ s
    · obtain ⟨C,m,n⟩ := h.bounded i hi
      exact ⟨C,m,fun _ => n⟩
    · exact ⟨1,OrderedRing.zero_lt_one,fun h => (hi h).elim⟩
  let C := fun i => Classical.choose (ex i)
  let den := fun w => vol s (fun i => (p i w)^L)
  have dp : ∀ w, Allowed w → 0 < den w := fun w hw =>
    posVol (fun i hi => pwpos (h.pos _ hw i hi) L)
  have bound (w : E → K) (hw : Allowed w) : toll s u w ≤ vol s C * den w := by
    unfold toll den
    rw [← vol_mul]
    exact vol_le (fun i hi => (Classical.choose_spec (ex i)).2 hi w hw)
      (fun _ _ => posVol fun e _ => (hw e).1)
  have one : Allowed (fun _ : E => (1:K)) := fun _ => ⟨OrderedRing.zero_lt_one, Std.le_refl _⟩
  obtain ⟨w,hw,max_⟩ := half cp (toll s u) den ⟨_,one⟩
    (fun w hw => ⟨toll_pos s u hw,dp w hw⟩) (vol s C) bound
  refine ⟨w,hw,fun i hi e => ?_⟩
  apply Classical.byContradiction
  intro no
  have v := hw.slash e
  have hq : 32*den (slash w e) ≤ den w := by
    apply vol_gain (i:=i) (m:=hi)
    · exact fun j hj => lepow (h.reduce _ hw j hj _) (h.pos _ v _ hj) _
    · exact fun j hj => pwpos (h.pos _ v _ hj) L
    · exact jump (h.pos _ hw _ hi) (h.pos _ v _ hi) (h.reduce _ hw _ hi _) (by grind)
  have tp := toll_pos s u v
  have dd := dp _ v
  have hP : toll s u w ≤ 16 * toll s u (slash w e) := by
    rw [toll_step s h.distinct e]
    exact OrderedRing.mul_le_mul_of_nonneg_right (times_two (h.four e)) (Std.le_of_lt tp)
  have g1 := OrderedRing.mul_le_mul_of_nonneg_left hq (Std.le_of_lt tp)
  have g2 := OrderedRing.mul_le_mul_of_nonneg_right hP (Std.le_of_lt dd)
  have g3 := max_ _ v
  grind

end
end Aperture101.Variation
