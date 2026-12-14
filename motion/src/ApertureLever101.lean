import ApertureBessel101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {x y z u : K}

theorem drop_right (p : 0 < y) (a : x*y ≤ z*y) : x ≤ z := by
  apply Classical.byContradiction
  intro no
  have := OrderedRing.mul_lt_mul_of_pos_right (show z < x by grind) p
  grind

theorem drop_left (p : 0 < y) (a : y*x ≤ y*z) : x ≤ z := by
  apply drop_right p;grind

theorem div_ok (p : 0 < y) : x/y*y=x := by grind
theorem div_nonneg (p : 0 ≤ x) (q : 0 < y) : 0 ≤ x/y := by
  apply drop_right q
  rw [div_ok q]; grind
theorem div_positive (p : 0 < x) (q : 0 < y) : 0 < x/y := by
  have := div_nonneg (Std.le_of_lt p) q
  have := div_ok (x:=x) q
  by_cases h : x/y = 0
  · rw [h] at this;grind
  · grind

theorem le_mul (a : x ≤ y) (b : z ≤ u) (p : 0 ≤ x) (q : 0 ≤ z) :
    x*z ≤ y*u := by
  have := OrderedRing.mul_le_mul_of_nonneg_left b p
  have := OrderedRing.mul_le_mul_of_nonneg_right a (show 0 ≤ u by grind)
  grind

omit [Std.LawfulOrderLT K] in
theorem pwpos (p : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero];exact OrderedRing.zero_lt_one
  | succ n h => rw [Semiring.pow_succ];exact OrderedRing.mul_pos h p

theorem lepow (a : x ≤ y) (p : 0 < x) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => grind
  | succ n h =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact le_mul h a (Std.le_of_lt (pwpos p _)) (Std.le_of_lt p)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mulpow (x y : K) (n : Nat) : (x*y)^n = x^n*y^n := by
  induction n <;> simp only [Semiring.pow_zero,Semiring.pow_succ] <;> grind

theorem grow (p : 0 ≤ x) (n : Nat) : 1 + (n:K) * x ≤ (1+x)^n := by
  induction n with
  | zero => grind
  | succ n h =>
    have pos : 0 ≤ (n:K) := by grind
    have q := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg pos p) p
    have r := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 1+x by grind)
    rw [Semiring.pow_succ];grind

theorem jump {L : Nat} (p : 0 < x) (q : 0 < y) (h : y ≤ x)
    (c : 64*x < (L:K)*(2*(x-y))) : 32*y^L ≤ x^L := by
  let a := (x-y)/x
  have pos : 0 ≤ a := div_nonneg (by grind) p
  have eq : a*x=x-y := div_ok p
  have big : 32 ≤ (L:K)*a := by
    apply drop_right p
    rw [Semiring.mul_assoc,eq];grind
  have small : y*(1+a) ≤ x := by
    have := OrderedRing.mul_le_mul_of_nonneg_right h pos
    grind
  have y0 := pwpos q L
  have gr := grow pos L
  have g := OrderedRing.mul_le_mul_of_nonneg_left (show 32 ≤ (1+a)^L by grind) (Std.le_of_lt y0)
  have right := lepow small (OrderedRing.mul_pos q (by grind)) L
  rw [mulpow] at right;grind


variable {s : List V}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem vol_mul (s : List V) (f g : V → K) :
    vol s (fun i => f i*g i) = vol s f * vol s g := by
  induction s <;> simp_all <;> grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem vol_eq {f g : V → K} (h : ∀ i ∈ s, f i = g i) : vol s f = vol s g := by
  induction s <;> simp_all

theorem vol_le {f g : V → K} (h : ∀ i ∈ s, f i ≤ g i)
    (p : ∀ i ∈ s, 0 < f i) : vol s f ≤ vol s g := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.forall_mem_cons,vc] at *
    exact le_mul h.1 (ih h.2 p.2) (Std.le_of_lt p.1) (Std.le_of_lt (posVol p.2))

theorem vol_gain {f g : V → K} (h : ∀ i ∈ s, f i ≤ g i)
    (p : ∀ i ∈ s, 0 < f i) {i} (m : i ∈ s) (big : 32*f i ≤ g i) :
    32*vol s f ≤ vol s g := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    simp only [List.forall_mem_cons,vc] at h p ⊢
    rw [List.mem_cons] at m
    rcases m with rfl | m
    · rw [← Semiring.mul_assoc]
      exact le_mul big (vol_le h.2 p.2)
        (Std.le_of_lt (OrderedRing.mul_pos (by grind) p.1)) (Std.le_of_lt (posVol p.2))
    · have f1 := ih h.2 p.2 m
      rw [show 32*(f j*vol s f)=f j*(32*vol s f) by grind]
      exact le_mul h.1 f1 (Std.le_of_lt p.1)
        (Std.le_of_lt (OrderedRing.mul_pos (by grind) (posVol p.2)))

def Allowed (w : E → K) := ∀ e, 0 < w e ∧ w e ≤ 1
def slash (w : E → K) (e : E) := fun f => if f = e then w f / 2 else w f

variable {w : E → K}

theorem Allowed.slash (p : Allowed w) (e : E) : Allowed (slash w e) := by
  intro f
  have := p f
  unfold Variation.slash
  split <;> grind

theorem vol_step (t : List E) (n : t.Nodup) (e : E) :
    vol t w = (if e ∈ t then 2 else 1) * vol t (slash w e) := by
  induction t with
  | nil => simp <;> grind
  | cons f t ih =>
    obtain ⟨m,nt⟩ := List.nodup_cons.mp n
    rw [vc,vc,ih nt]
    by_cases h : f=e
    · subst f
      simp only [List.mem_cons,m,slash,if_true,if_false];grind
    · simp only [List.mem_cons,slash,h,if_false];grind

def toll (s : List V) (u : V → List E) (w : E → K) := vol s (fun i => vol (u i) w)

theorem toll_step {u : V → List E} (s : List V) (n : ∀ i ∈ s,(u i).Nodup) (e : E) :
    toll s u w = 2^(Net.part s (fun i => e ∈ u i)).length * toll s u (slash w e) := by
  unfold toll Net.part
  induction s with
  | nil => simp <;> grind
  | cons i s ih =>
    rw [List.forall_mem_cons] at n
    rw [vc,vc,vol_step _ n.1 e,ih n.2]
    by_cases h : e∈u i <;> simp [h,Semiring.pow_succ] <;> grind

omit [Std.LawfulOrderLT K] in
theorem toll_pos (s : List V) (u : V → List E) (p : Allowed w) : 0 < toll s u w :=
  posVol fun _ _ => posVol fun e _ => (p e).1

end
end Aperture101.Variation
