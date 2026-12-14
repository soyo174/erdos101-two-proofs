import ApertureRank101
/- Quantized induction on the density coefficient. Uniform constants are
independent of the input cardinality. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}
variable {r w : Bank V E} {s u : List V} {t z : List E}
variable {D K C Q b R n k : Nat}

def Decoupled (r w : Bank V E) (T : List E) (K : Nat) :=
  ∀ (s u : List V) (t : List E), t ⊆ T → Net r w s u t →
    let n := max s.length u.length
    2 ≤ t.length → Heavy r s t K n → Heavy w u t K n →
     (∃ P, Split r w u t P) ∨ (∃ P, Split w r s t P)

def GoodDegree (r : Bank V E) (s : List V) (t : List E) (Q b a : Nat) :=
  ∀ i ∈ s, b*a < Q*(deg r t i).length

theorem erase_len {i : V} (nd : s.Nodup) (m : i ∈ s) :
    (part s (fun j => j ≠ i)).length + 1 = s.length := by
  have e := balance s (fun j => j = i)
  have l : (part s (fun j => j = i)).length = 1 := by
    have a : part s (fun j => j = i) ⊆ [i] := by intro j hj; simp [(mem.mp hj).2]
    have c : [i] ⊆ part s (fun j => j = i) := by simp [m]
    have x := (cell nd).length_le_of_subset a
    have y := (show [i].Nodup by simp).length_le_of_subset c
    simp at x y; omega
  change (part s (fun j => j = i)).length + (part s (fun j => j ≠ i)).length = s.length at e
  omega

theorem both_heavy (net : Net r w s u t) (high : GoodDegree r s t Q b u.length)
    (high' : GoodDegree w u t Q b s.length)
    (hp : 0 < D) (rate : Q ≤ D*b) : Heavy r s t (D*D) (max s.length u.length) := by
  have go (a k : Nat) (h : b*a < Q*k) : a ≤ D*k := by
    have := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right k rate)
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (a:=b) (b:=a) (c:=D*k) (by grind))
  intro i hi
  have m := go _ _ (high i hi)
  have un : ∃ e, e ∈ t := by
    by_cases et : t = []
    · have p := high i hi
      simp [et,deg,part] at p
    · cases t with
      | nil => contradiction
      | cons h t => exact ⟨h,by simp⟩
  obtain ⟨e,he⟩ := un
  have v := go _ _ (high' _ (net.right.row _ he).1)
  have w' := Nat.le_trans v (Nat.mul_le_mul_left D (net.right.partner net.nd))
  have b1 := Nat.le_trans w' (Nat.mul_le_mul_left D m)
  have b2 := Nat.le_trans m (Nat.mul_le_mul_right (deg r t i).length
    (show D ≤ D*D from Nat.le_mul_of_pos_right D hp))
  rw [Nat.mul_assoc]
  exact Nat.max_le.mpr ⟨ b1,by rwa [← Nat.mul_assoc]⟩

theorem charge_bound (net : Net r w s u t) {P : E → Prop}
    (h : Split r w u t P) (hs : Heavy r s t (D*D) n) (hu : Heavy w u t (D*D) n)
    (prev : Limit r w t Q (b+1) R) (hp : 0 < D) (rate : Q ≤ D*b)
    (ec : C = 4*D*(D*D)) (q : Q = 4*C*C)
    (hn : C ≤ n) (size : s.length*u.length ≤ n*n) :
    Q*t.length ≤ b*s.length*u.length + 2*R := by
  have kp : 0 < D*D := Nat.mul_pos hp hp
  have pos : 0 < C := by rw [ec]; exact Nat.mul_pos (Nat.mul_pos (by decide) hp) kp
  let k := n/C
  have kl : C*k ≤ n := Nat.mul_div_le _ _
  have big : ∀ j, n ≤ D*D*j → 4*D*k ≤ j := by
    intro j hj
    apply Nat.le_of_mul_le_mul_left _ kp
    have e := Nat.le_trans kl hj
    rw [ec] at e
    grind
  obtain ⟨e,he,_⟩ := h.lo
  have hh := big _ (heavy_size hu net.right net.nd ⟨e,he⟩)
  have hk : k ≤ u.length :=
    Nat.le_trans (Nat.le_mul_of_pos_left k (show 0 < 4*D from Nat.mul_pos (by decide) hp)) hh
  have rich (j) (hj : n ≤ D*D*j) : 4*Q*k ≤ (b+1)*j := by
    have bound := Nat.mul_le_mul_left b (big j hj)
    have v := Nat.mul_le_mul_right (4*k) rate
    grind
  have save := rank_charge net h hs prev hk rich
  have h1 : 1 ≤ k := Nat.le_div_iff_mul_le pos |>.mpr (by simpa using hn)
  have kn : n < C*(k+1) := Nat.lt_mul_div_succ _ pos
  have kn' : n ≤ 2*C*k := by
    have b' := Nat.mul_le_mul_left C h1
    grind
  have lim := Nat.le_trans size (Nat.mul_le_mul kn' kn')
  have gain : s.length*u.length ≤ 2*Q*k*k := by
    rw [q]; grind
  grind

theorem regular (net : Net r w s u t)
    (prev : ∀ s' u' z, z ⊆ t → Net r w s' u' z → s'.length+u'.length < s.length+u.length →
      Q*z.length ≤ b*s'.length*u'.length+R)
    (high : b*s.length*u.length+R < Q*t.length) : GoodDegree r s t Q b u.length := by
  intro i hi
  have cap := prev _ _ _ (sub _ _) (net.erase i) (by
    have := erase_len net.left.nd hi; omega)
  have bal := congrArg (fun j => Q*j) (balance t (fun e => At r e i))
  have erase := congrArg (fun j => b*j*u.length) (erase_len net.left.nd hi)
  unfold deg
  grind

theorem improve {T : List E} (axis : Decoupled r w T (D*D))
    (prev : Limit r w T Q (b+1) R)
    (hp : 0 < D) (rate : Q ≤ D*b) (ec : C = 4*D*(D*D)) (q : Q = 4*C*C) :
    Limit r w T Q b (2*R + Q*C*C) := by
  have cp : 0 < C := by
    rw [ec]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.mul_pos hp hp)
  have aux (fuel : Nat) : ∀ (s u : List V) (t : List E), t ⊆ T → Net r w s u t →
      s.length+u.length < fuel → Q*t.length ≤ b*s.length*u.length + (2*R+Q*C*C) := by
    induction fuel with
    | zero => intro s u t _ _ f; omega
    | succ fuel ih =>
      intro s u t st net f
      let n := max s.length u.length
      have a : s.length ≤ n := Nat.le_max_left _ _
      have a' : u.length ≤ n := Nat.le_max_right _ _
      by_cases small : t.length ≤ C*C
      · have := Nat.mul_le_mul_left Q small
        grind
      have hn : C ≤ n := by
        have le := Nat.le_trans (net.left.area net.nd) (Nat.mul_le_mul a a)
        by_cases hc : n ≤ C
        · exact (small (Nat.le_trans le (Nat.mul_le_mul hc hc))).elim
        · omega
      have m : 2 ≤ t.length := by
        have := Nat.mul_pos cp cp; omega
      apply Nat.le_of_not_gt
      intro high
      have left : GoodDegree r s t Q b u.length := by
        refine regular net ?_ high
        intro s' u' z zt h f'
        exact ih _ _ _ (fun _ e => st (zt e)) h (by omega)
      have right : GoodDegree w u t Q b s.length := by
        refine regular net.flip ?_ (by grind : b*u.length*s.length+(2*R+Q*C*C) < Q*t.length)
        intro u' s' z zt h f'
        have := ih _ _ _ (fun _ e => st (zt e)) h.flip (by omega)
        grind
      have hx := both_heavy net left right hp rate
      have hy := both_heavy net.flip right left hp rate
      rw [Nat.max_comm] at hy
      have localLimit : Limit r w t Q (b+1) R :=
        fun _ _ _ sub' g => prev _ _ _ (fun _ e => st (sub' e)) g
      rcases axis s u t st net m hx hy with ⟨P,p⟩|⟨P,p⟩
      · have := charge_bound net p hx hy localLimit hp rate ec q hn (Nat.mul_le_mul a a')
        grind
      · have := charge_bound net.flip p hy hx localLimit.flip hp rate ec q hn (Nat.mul_le_mul a' a)
        grind
  exact fun s u t st net => aux (s.length+u.length+1) s u t st net (by omega)

/-- A remainder uniform over every admissible finite system, including relabelings. -/
theorem descent (hp : 0 < D) (rate : Q ≤ D*b) (ec : C = 4*D*(D*D)) (q : Q = 4*C*C) :
    ∃ R : Nat, ∀ (r w : Bank V E) (T : List E),
      Decoupled r w T (D*D) → Limit r w T Q b R := by
  suffices hi : ∀ m b : Nat, Q ≤ D*b → Q ≤ m+b →
      ∃ R : Nat, ∀ (r w : Bank V E) (T : List E),
        Decoupled r w T (D*D) → Limit r w T Q b R from hi Q b rate (by omega)
  intro m
  induction m with
  | zero =>
    intro b _ limit
    refine ⟨0,?_⟩
    intro r w T _ s u t _ net
    have area : t.length ≤ s.length*u.length := by
      rcases Nat.le_total s.length u.length with h|h
      · exact Nat.le_trans (net.left.area net.nd) (Nat.mul_le_mul_left _ h)
      · exact Nat.le_trans (net.right.area net.nd) (Nat.mul_le_mul_right _ h)
    have v := Nat.mul_le_mul (show Q ≤ b by omega) area
    grind
  | succ m ih =>
    intro b step limit
    obtain ⟨R,prev⟩ := ih (b+1) (Nat.le_trans step (Nat.mul_le_mul_left _ (by omega))) (by omega)
    exact ⟨2*R+Q*C*C,fun r w T axis => improve axis (prev r w T axis) hp step ec q⟩

theorem few (D : Nat) (hp : 0 < D) :
    ∃ R : Nat, ∀ (r w : Bank V E) (s u : List V) (t : List E),
      Decoupled r w t (D*D) → Net r w s u t → D*t.length ≤ s.length*u.length + R := by
  let C := 4*D*(D*D)
  let b := 64*D*(D*D)*(D*D)
  have bp : 0 < b := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.mul_pos hp hp))
    (Nat.mul_pos hp hp)
  have q : D*b = 4*C*C := by unfold C b; grind
  obtain ⟨R,hR⟩ := descent (V:=V) (E:=E) hp (Nat.le_refl (D*b)) (C:=C) rfl q
  refine ⟨R,?_⟩
  intro r w s u t axis net
  have bound := hR r w t axis s u t (fun _ hi => hi) net
  have lr := Nat.le_mul_of_pos_left R bp
  apply Nat.le_of_mul_le_mul_left _ bp
  grind

end
end Aperture101.Net
