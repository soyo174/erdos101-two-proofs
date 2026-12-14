import HolonomyFour101
import HolonomyAnchor101

/- Approximate multiplicative calibration with completely variable C weights.
   If all reports at a pencil fit one multiplicative interval, every short
   loop is close to flat in absolute horizontal units. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 900000
variable {V E K : Type} {r : Row V E} {s : List V} {t : List E}
  {a b c : V} {P Q : V × V} {u : List V} {p q : List (V × V)}
  [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x w : V → K} {L δ η : K}

def Fit (r : Row V E) (t : List E) (x w : V → K) (η : K) :=
  (∀ i, 0 < w i) ∧ ∀ a b P Q, Leg r t a b P Q →
    w a * (x P.1 - x P.2) ≤ (1+η)*(w b * (x Q.1 - x Q.2))

theorem Fit.path (f : Fit r t x w η) (g : Gap r t x) (ep : 0 ≤ η)
    (z : Trace r t a b u p q) :
    w a * eval x p ≤ (1+η)^u.length * (w b * eval x q) := by
  induction z with
  | nil => rw [List.length_nil,Semiring.pow_zero,Semiring.one_mul]; exact Std.le_refl _
  | @cons a b c P Q v p q edge rest ih =>
    have l := f.2 _ _ _ _ edge
    have e := (rest.pos g).1
    have m := (edge.pos g).2
    have b1 := OrderedRing.mul_le_mul_of_nonneg_right l (Std.le_of_lt e)
    have b2 := OrderedRing.mul_le_mul_of_nonneg_left ih
      (Std.le_of_lt (OrderedRing.mul_pos (show (0:K) < 1+η by grind) m))
    cases P; cases Q
    rw [List.length_cons,Semiring.pow_succ,eval,eval]
    dsimp only at b1 b2
    grind

theorem Fit.closed (f : Fit r t x w η) (g : Gap r t x) (ep : 0 ≤ η)
    (z : Trace r t a a u p q) (len : u.length = 4) :
    eval x p ≤ (1+η)^4 * eval x q := by
  have h := f.path g ep z
  rw [len] at h
  apply Classical.byContradiction
  intro no
  have := OrderedRing.mul_lt_mul_of_pos_left (show (1+η)^4 * eval x q < eval x p by grind) (f.1 a)
  grind

theorem fourth_step {P Q : K} (ep : 0 ≤ η) (cap : η ≤ 1) (h : P ≤ (1+η)^4 * Q)
    (b : Box (L^4) Q) (qp : 0 < Q) : P-Q ≤ 15*η*L^4 := by
  have h1 : η*η ≤ η := by
    have := OrderedRing.mul_le_mul_of_nonneg_left cap ep; grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 ep
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 ep
  have h4 : (1+η)^4 ≤ 1+15*η := by grind
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right h4 (Std.le_of_lt qp)
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left b.2 (show (0:K) ≤ 15*η by grind)
  grind

theorem Fit.four (f : Fit r t x w η) (g : Gap r t x) (bin : Bound r t x L)
    (ep : 0 ≤ η) (cap : η ≤ 1) : Four r t x (15*η*L^4) := by
  intro a u p q tr len
  obtain ⟨v,hv,back⟩ := tr.rev
  have size := tr.size g bin
  have size' := back.size g bin
  have up := f.closed g ep tr len
  have down := f.closed g ep back (hv.trans len)
  rw [eval_rev,eval_rev] at down
  rw [len] at size
  rw [eval_rev,hv,len] at size'
  have r1 := fourth_step ep cap up size (tr.pos g).2
  have r2 := fourth_step ep cap down size' (tr.pos g).1
  unfold Box
  grind


/-- The reports use only the C weight. At A they are w_C·(τ−1),
    at B they are w_C·τ. The two types are disjoint by Gap. -/
def Stem (r : Row V E) (i : V) (e : E) := r.A e = i ∨ r.B e = i

def report (r : Row V E) (x w : V → K) (i : V) (e : E) :=
  w (r.C e) * (x (r.C e) - x (if r.A e = i then r.B e else r.A e))
    / (x (r.B e) - x (r.A e))

def Tame (r : Row V E) (t : List E) (x w : V → K) (η : K) :=
  ∀ i e, e ∈ t → Stem r i e → ∀ f, f ∈ t → Stem r i f →
    report r x w i e ≤ (1+η)*report r x w i f

theorem report_mul (g : Gap r t x) {i : V} {e : E} (he : e ∈ t) (w : V → K) :
    report r x w i e * (x (r.B e)-x (r.A e)) =
      w (r.C e)*(x (r.C e)-x (if r.A e = i then r.B e else r.A e)) := by
  have := (g e he e he).1
  exact Field.div_mul_cancel (by grind)

theorem report_pos (g : Gap r t x) (wp : ∀ i, 0 < w i) {i : V} {e : E} (he : e ∈ t) :
    0 < report r x w i e := by
  have m := g e he e he
  have d : 0 < x (r.C e)-x (if r.A e = i then r.B e else r.A e) := by split <;> grind
  have b := OrderedRing.mul_pos (wp (r.C e)) d
  have c := report_mul (i:=i) g he w
  by_cases h : report r x w i e ≤ 0
  · have := OrderedRing.mul_le_mul_of_nonneg_right h
      (show 0 ≤ x (r.B e)-x (r.A e) by grind); grind
  · grind

theorem Tame.fit (h : Tame r t x w η) (g : Gap r t x) (wp : ∀ i, 0 < w i) :
    ∃ w', Fit r t x w' η := by
  let pen := fun i => ∃ e ∈ t, Stem r i e
  let z := fun i => if a : pen i then report r x w i a.choose else w i
  have zp (i : V) : 0 < z i := by
    unfold z
    split
    · rename_i a; exact report_pos g wp a.choose_spec.1
    · exact wp i
  have zc {e : E} (he : e ∈ t) : z (r.C e) = w (r.C e) := by
    have h : ¬pen (r.C e) := by
      rintro ⟨f,hf,c⟩
      have := g f hf e he
      have := g f hf f hf
      unfold Stem at c
      grind
    exact dif_neg h
  have paired (i : V) {e : E} (he : e ∈ t) (p : Stem r i e) :
      z i * (x (r.B e)-x (r.A e)) ≤
        (1+η)*(z (r.C e)*(x (r.C e)-x (if r.A e = i then r.B e else r.A e))) ∧
      z (r.C e)*(x (r.C e)-x (if r.A e = i then r.B e else r.A e)) ≤
        (1+η)*(z i * (x (r.B e)-x (r.A e))) := by
    have q : pen i := ⟨e,he,p⟩
    have zp : z i = report r x w i q.choose := dif_pos q
    have pos : 0 ≤ x (r.B e)-x (r.A e) := by have := g e he e he; grind
    have l := OrderedRing.mul_le_mul_of_nonneg_right
      (h i _ q.choose_spec.1 q.choose_spec.2 _ he p) pos
    have r' := OrderedRing.mul_le_mul_of_nonneg_right
      (h i _ he p _ q.choose_spec.1 q.choose_spec.2) pos
    rw [zc he]
    rw [zp,← report_mul (i:=i) g he w]
    rw [Semiring.mul_assoc (1+η)] at l r'
    exact ⟨l,r'⟩
  refine ⟨z,zp,?_⟩
  intro i j P Q edge
  cases edge <;> rename_i e he <;>
    have a := paired _ he (.inl rfl) <;>
    have b := paired _ he (.inr rfl) <;>
    have n : r.A e ≠ r.B e := by have := g e he e he; grind
  all_goals
    simp only [if_neg n] at a b
    first | exact a.1 | exact a.2 | exact b.1 | exact b.2

theorem Tame.four (h : Tame r t x w η) (g : Gap r t x) (bin : Bound r t x L)
    (wp : ∀ i, 0 < w i) (ep : 0 ≤ η) (cap : η ≤ 1) :
    Four r t x (15*η*L^4) := by
  obtain ⟨z,f⟩ := h.fit g wp
  exact f.four g bin ep cap


def Jump (r : Row V E) (x w : V → K) (η : K) (e f : E) :=
  ∃ i, Stem r i e ∧ Stem r i f ∧ (1+η)*report r x w i f < report r x w i e

theorem Discord.jump (h : Discord r x δ t) (g : Gap r t x) (bin : Bound r t x L)
    (wp : ∀ i, 0 < w i) (ep : 0 ≤ η) (cap : η ≤ 1) (small : 15*η*L^4 ≤ δ) :
    ∃ e ∈ t, ∃ f ∈ t, e ≠ f ∧ Jump r x w η e f := by
  obtain ⟨a,v,p,q,tr,len,bad⟩ := h
  apply Classical.byContradiction
  intro no
  have h : Tame r t x w η := by
    intro i e he hi f hf fi
    by_cases eq : e = f
    · subst f
      have m := report_pos (i:=i) g wp he
      have := OrderedRing.mul_le_mul_of_nonneg_right ep (Std.le_of_lt m)
      grind
    · exact Classical.byContradiction fun fail =>
        no ⟨_,he,_,hf,eq,i,hi,fi,by grind⟩
  exact bad ((h.four g bin wp ep cap _ _ _ _ tr len).widen small)

end
end Array101.Hol
#print axioms Array101.Hol.Fit.four
#print axioms Array101.Hol.Tame.fit
#print axioms Array101.Hol.Discord.jump
