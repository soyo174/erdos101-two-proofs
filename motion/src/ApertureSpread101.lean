import ApertureGram101
namespace Aperture101.Variation
open Lean.Grind Classical
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 900000
variable {I V E K T : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

variable {s : List V} {t : List E} {w : E → K} {L : Nat} {g : E → K×K}

def Sharp (t : List E) (g : E → K×K) :=
  ∀ e ∈ t, ∀ f ∈ t, e ≠ f → wedge (g e) (g f) ≠ 0

theorem sq_pos {a : K} (h : a ≠ 0) : 0 < a^2 := by
  have := OrderedRing.sq_nonneg (a:=a)
  have : a^2 ≠ 0 := by grind
  grind

theorem det_pos (two : 2 ≤ t.length) (nd : t.Nodup) (sh : Sharp t g)
    (p : Allowed w) : 0 < det t w g := by
  match t with
  | [] => contradiction
  | e::[] => contradiction
  | e::f::t =>
    have ne : e ≠ f := by simp at nd; grind
    have h := sq_pos (sh e (by simp) f (by simp) ne)
    have k := pair_cost (t:=e::f::t) (g:=g) (e:=e) (f:=f) p (by simp) (by simp)
    have u := OrderedRing.mul_pos (OrderedRing.mul_pos (p e).1 (p f).1) h
    grind

theorem vol_small (t : List E) (p : Allowed w) : vol t w ≤ 1 := by
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [vc]
    have := le_mul (p e).2 ih (Std.le_of_lt (p e).1)
      (Std.le_of_lt (posVol (s:=t) (f:=w) (fun i _ => (p i).1)))
    grind

/-- Lower bound the weighted determinant by disjoint pairs in the star.
No minimum angle is imposed; the constant depends on the individual data. -/
theorem paired (sh : Sharp t g)
    (r : List E) (sub : r ⊆ t) (nr : r.Nodup) (size : 2*L ≤ r.length) :
    ∃ C : K, 0 < C ∧ ∀ w, Allowed w → vol r w ≤ C*(det t w g)^L := by
  induction L generalizing r with
  | zero =>
    exact ⟨1,OrderedRing.zero_lt_one,fun w hw => by rw [Semiring.pow_zero,Semiring.one_mul]; exact vol_small _ hw⟩
  | succ L ih =>
    match r with
    | [] => simp at size
    | e::[] => simp at size;omega
    | e::f::r =>
      obtain ⟨he,nf⟩ := List.nodup_cons.mp nr
      have ne : e ≠ f := fun h => he (by simp [h])
      have i := sub (show e ∈ e::f::r by simp)
      have j := sub (show f ∈ e::f::r by simp)
      have sr : r ⊆ t := fun _ h => sub (by simp [h])
      have small : 2*L ≤ r.length := by simp only [List.length_cons] at size;omega
      obtain ⟨C,cp,b⟩ := ih r sr (List.nodup_cons.mp nf).2 small
      let a := (wedge (g e) (g f))^2
      have ap : 0 < a := sq_pos (sh _ i _ j ne)
      have ep : 0 < (2:K)/a := div_positive (by grind) ap
      refine ⟨(2/a)*C,OrderedRing.mul_pos ep cp,?_⟩
      intro w p
      have pc : w e * w f * a ≤ 2*det t w g := pair_cost p i j
      have x : w e * w f ≤ (2/a)*det t w g := by
        apply drop_right ap
        rw [show 2/a*det t w g*a = (2/a*a)*det t w g by grind,div_ok ap]
        exact pc
      have y := le_mul x (b w p) (Std.le_of_lt (OrderedRing.mul_pos (p e).1 (p f).1))
        (Std.le_of_lt (posVol (s:=r) (f:=w) (fun i _ => (p i).1)))
      rw [vc,vc,Semiring.pow_succ]
      grind


def ends (s : List V) (u : V → List E) (e : E) := Net.part s (fun i => e ∈ u i)

structure Mesh (s : List V) (u : V → List E) (L : Nat) (a : V → E → K×K) : Prop where
  labels : s.Nodup
  rows : ∀ i ∈ s, (u i).Nodup
  scarce : ∀ e, (ends s u e).length ≤ 4
  unique : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ e ∈ u i, ∀ f ∈ u i, e ∈ u j → f ∈ u j → e = f
  degree : ∀ i ∈ s, 2*L ≤ (u i).length
  turn : ∀ i ∈ s, Sharp (u i) (a i)

variable {u : V → List E} {a : V → E → K×K}

theorem Mesh.invert (h : Mesh s u L a) (pl : 0 < L)
    (p : Allowed w) {i : V} (hi : i ∈ s) : 0 < det (u i) w (a i) :=
  det_pos (by have := h.degree i hi;omega) (h.rows i hi) (h.turn i hi) p

theorem Mesh.scale (h : Mesh s u L a) (pl : 0 < L) (cp : Supremum K) :
    ∃ w : E → K, Allowed w ∧ ∀ i ∈ s, ∀ e ∈ u i,
      (L:K) * lev (u i) w (a i) e ≤ 64 := by
  have tt : Targets s u L (fun i w => det (u i) w (a i)) := by
    refine ⟨h.rows,h.scarce,fun w p _ hi => h.invert pl p hi,?_,?_⟩
    · exact fun i hi => paired (h.turn i hi) (u i) (fun _ h => h) (h.rows i hi) (h.degree i hi)
    · intro w p i hi e
      have b := delta w (u i) (h.rows i hi) (a i) e
      have c := OrderedRing.mul_nonneg (Std.le_of_lt (p e).1) (gap_pos p (u i) (a i) (a i e))
      split at b <;> grind
  obtain ⟨w,p,good⟩ := tt.bridge cp
  refine ⟨w,p,?_⟩
  intro i hi e he
  have b := good i hi e
  rw [delta w (u i) (h.rows i hi) (a i) e,if_pos he] at b
  apply drop_right (h.invert pl p hi)
  rw [Semiring.mul_assoc]
  unfold lev
  rw [div_ok (h.invert pl p hi)]
  exact b

end
end Aperture101.Variation
