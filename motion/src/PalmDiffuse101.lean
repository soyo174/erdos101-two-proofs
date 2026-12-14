import PalmReturns101

/- No common approximate ratio may carry positive mass. The same
conclusion holds around opposing label targets at any common C weight. -/
namespace Array101.Hol.Physical
open Lean.Grind Classical Aperture101 CapVal101 CapViewAD101 Local
open CapAD101 (Quad)
open Aperture101.Net (dots Shines)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K}
  {slot : Quad V → V} {e f : Quad V} {k Q : Nat} {ε η R : K}

def calibrated (x w a b : V → K) (ε : K) (e : Quad V) :=
  Box (ε*w e.c) (report dots x w e.a e - a e.a) ∧
  Box (ε*w e.c) (report dots x w e.b e - b e.b)

theorem unscaled_report (gap : Gap dots E x) (w : V → K) (i : V) (he : e ∈ E) :
    report dots x w i e = w e.c * report dots x (fun _ => 1) i e := by
  have m := gap e he e he
  have n : x (dots.B e) - x (dots.A e) ≠ 0 := by grind
  have a := report_mul (i:=i) gap he w
  have b := report_mul (i:=i) gap he (fun _ => 1)
  change _ = w (dots.C e) * _
  grind

theorem calibrated_tame (gr : FrameGraph S E (point x y)) (gap : Gap dots E x)
    (bd : ∀ i ∈ S, Box R (x i)) (hp : 0 < η) (le : η ≤ 1) (rp : 0 < R)
    (w a b : V → K) (wp : ∀ i, 0 < w i) :
    Tame dots (select E (calibrated x w a b ((η/(2*R))/2))) x w (3*η) := by
  let z := (η/(2*R))/2
  have ep : 0 ≤ z := by
    have id₀ : z*2 = η/(2*R) := Field.div_mul_cancel (by grind)
    have id : η/(2*R)*(2*R) = η := Field.div_mul_cancel (by grind)
    by_cases h : z ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 4*R by grind)
      grind
    · grind
  have fit (slot : Quad V → V) (stem : slot = Quad.a ∨ slot = Quad.b)
      (u : V → K) (e) (he : e ∈ E)
      (bx : Box (z*w e.c) (report dots x w (slot e) e - u (slot e))) :
      Close η (report dots x w (slot e) e) (u (slot e)) := by
    have h1 := (revisit_eq gr gap bd hp rp stem he).1
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt (wp e.c))
    have h3 := unscaled_report gap w (slot e) he
    have id₀ : z*2 = η/(2*R) := Field.div_mul_cancel (by grind)
    have qe : 2*(z * w e.c) ≤ η * report dots x w (slot e) e := by
      rw [h3]
      rw [← id₀] at h2
      grind
    unfold Close
    unfold Box at bx
    have m := OrderedRing.mul_le_mul_of_nonneg_left bx.2 (Std.le_of_lt hp)
    have n := OrderedRing.mul_le_mul_of_nonneg_right le (OrderedRing.mul_nonneg ep (Std.le_of_lt (wp e.c)))
    have b := OrderedRing.mul_nonneg ep (Std.le_of_lt (wp e.c))
    grind
  intro i e he se f hf sf
  obtain ⟨me,a1,b1⟩ := select_in he
  obtain ⟨mf,a2,b2⟩ := select_in hf
  have ie := gap e me f mf
  have jf := gap f mf e me
  have vp : 0 < report dots x w i f := report_pos gap wp mf
  rcases se with h|h <;> rcases sf with j|j
  · subst i
    change f.a = e.a at j
    have r := fit Quad.a (.inl rfl) a f mf a2
    rw [j] at r
    exact Close.via (Std.le_of_lt hp) (by grind) vp (fit Quad.a (.inl rfl) a e me a1) r
  · grind
  · grind
  · subst i
    change f.b = e.b at j
    have r := fit Quad.b (.inr rfl) b f mf b2
    rw [j] at r
    exact Close.via (Std.le_of_lt hp) (by grind) vp (fit Quad.b (.inr rfl) b e me b1) r

theorem Cages.weighted (c : Cages V K) (bar : Barrier V K) (cp : Supremum K)
    (D Q : Nat) (hd : 0 < D) (hq : 0 < Q) :
    ∃ m : Nat, 0 < m ∧ ∀ R : K, 0 < R → ∃ ε : K, 0 < ε ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → S.length*S.length ≤ D*E.length →
        FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        ∀ w a b : V → K, (∀ i, 0 < w i) →
        Q*count E (calibrated x w a b ε) ≤ E.length := by
  obtain ⟨m,w⟩ := fine c.pick bar cp (D*Q) (Nat.mul_pos hd hq)
  refine ⟨m+1, by omega, ?_⟩
  intro R rp
  obtain ⟨δ,dp,ban⟩ := w R rp
  obtain ⟨η,hp,small,prec⟩ := tolerance dp rp
  have id₀ : (η/(2*R))/2*2 = η/(2*R) := Field.div_mul_cancel (by grind)
  have id : η/(2*R)*(2*R) = η := Field.div_mul_cancel (by grind)
  have ep : 0 < (η/(2*R))/2 := by
    by_cases h : (η/(2*R))/2 ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 4*R by grind)
      grind
    · grind
  refine ⟨_,ep,?_⟩
  intro S E x y Z sn dense gr thin sh gap bd w a b wp
  let F := select E (calibrated x w a b ((η/(2*R))/2))
  have sub : F.Sublist E := List.filter_sublist
  have gr' := gr.restrict (List.Sublist.refl _) sub (fun _ he => gr.g.vertices _ (sub.subset he))
  have g' : Gap dots F x := fun e he f hf => gap e (sub.subset he) f (sub.subset hf)
  have bound : Bound dots F x (2*R) := by
    intro e he
    obtain ⟨sa,_,sc,_⟩ := gr'.g.vertices e he
    have l := (bd _ sa).1
    have u := (bd _ sc).2
    change x e.c - x e.a ≤ _
    grind
  have tam := calibrated_tame gr gap bd hp (by grind) rp w a b wp
  have fit := tam.four g' bound wp (by grind) small
  apply Nat.le_of_not_gt
  intro no
  have reach := Nat.le_trans dense (Nat.mul_le_mul_left D (Nat.le_of_lt no))
  apply ban (Z:=Z) (by omega) gr' thin (fun _ he => sh _ (sub.subset he)) g' bd
    (by rw [Nat.pow_two,Nat.mul_assoc]; exact reach)
  intro i u p q t h
  exact (fit _ _ _ _ t h).widen prec

theorem Cages.diffuse (c : Cages V K) (bar : Barrier V K) (cp : Supremum K)
    (D Q : Nat) (hd : 0 < D) (hq : 0 < Q) :
    ∃ m : Nat, 0 < m ∧ ∀ R : K, 0 < R → ∃ ε : K, 0 < ε ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K},
        m ≤ S.length → S.length*S.length ≤ D*E.length →
        FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        ∀ τ₀ : K, Q*count E (fun e => Box ε (ratio dots x e - τ₀)) ≤ E.length := by
  obtain ⟨m,mp,w⟩ := c.weighted bar cp D Q hd hq
  refine ⟨m,mp,?_⟩
  intro R rp
  obtain ⟨ε,ep,l⟩ := w R rp
  refine ⟨ε,ep,?_⟩
  intro S E x y Z sn dense gr thin sh gap bd τ₀
  refine Nat.le_trans (Nat.mul_le_mul_left _ (count_mono _ ?_))
    (l sn dense gr thin sh gap bd (fun _ => 1) (fun _ => τ₀-1) (fun _ => τ₀)
      (fun _ => by grind))
  intro e he a
  have ta := (revisit_eq gr gap bd ep rp (.inl rfl) he).2
  have tb := (revisit_eq gr gap bd ep rp (.inr rfl) he).2
  have ij : (Quad.b : Quad V → V) ≠ Quad.a := by
    have h : x e.a + 1 ≤ x e.b := (gap e he e he).1
    intro no
    have := congrFun no e
    grind
  unfold calibrated
  rw [ta,tb,if_pos rfl,if_neg ij]
  unfold Box at *
  grind

end
end Array101.Hol.Physical
#print axioms Array101.Hol.Physical.Cages.weighted
#print axioms Array101.Hol.Physical.Cages.diffuse
