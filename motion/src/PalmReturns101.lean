import HolonomyRank101

/- Ordinary pencil-rank returns force near-collisions of both reports.
The error threshold is uniform in all sufficiently large return ranges. -/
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

def revisit (E : List (Quad V)) (Z : Quad V → K × K) (x : V → K)
    (ε : K) (k : Nat) (slot : Quad V → V) (e f : Quad V) :=
  slot f = slot e ∧ Within (ordinal E Z slot) k e f ∧
  Box ε (ratio dots x e - ratio dots x f)

def returns (E : List (Quad V)) (Z : Quad V → K × K) (x : V → K)
    (ε : K) (k Q : Nat) (e : Quad V) :=
  k ≤ Q * count E (revisit E Z x ε k Quad.a e) ∧
  k ≤ Q * count E (revisit E Z x ε k Quad.b e)

theorem revisit_eq (gr : FrameGraph S E (point x y)) (gap : Gap dots E x)
    (bd : ∀ i ∈ S, Box R (x i)) (hp : 0 < η) (rp : 0 < R)
    (stem : slot = Quad.a ∨ slot = Quad.b) (he : e ∈ E) :
    η/(2*R) ≤ η*report dots x (fun _ => 1) (slot e) e ∧
    report dots x (fun _ => 1) (slot e) e =
      ratio dots x e - (if slot = Quad.a then 1 else 0) := by
  let v := report dots x (fun _ => 1) (slot e) e
  have m := gap e he e he
  have mul : v * (x e.b-x e.a) = x e.c-x (if e.a = slot e then e.b else e.a) := by
    have t := report_mul (i:=slot e) gap he (fun _ => 1)
    rw [Semiring.one_mul] at t
    exact t
  have num : 1 ≤ x e.c-x (if e.a = slot e then e.b else e.a) := by
    change x e.a+1 ≤ x e.b ∧ x e.b+1 ≤ x e.c ∧ x e.c+1 ≤ x e.d at m
    split <;> grind
  have vp : 0 < v := report_pos gap (fun _ => by grind) he
  have va := gr.g.vertices e he
  have ab := (bd _ va.1).1
  have bb := (bd _ va.2.1).2
  have bound := OrderedRing.mul_le_mul_of_nonneg_left
    (show x e.b - x e.a ≤ 2*R by grind) (Std.le_of_lt vp)
  constructor
  · change η/(2*R) ≤ η*v
    have j := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ v*(2*R) by grind) (Std.le_of_lt hp)
    have id : η/(2*R)*(2*R) = η := Field.div_mul_cancel (by grind)
    apply Classical.byContradiction
    intro no
    have := OrderedRing.mul_lt_mul_of_pos_right (show η*v < η/(2*R) by grind)
      (show (0:K)<2*R by grind)
    grind
  · change v = _
    have d : x e.a+1 ≤ x e.b := m.1
    have id : ratio dots x e * (x e.b - x e.a) = x e.c - x e.a :=
      Field.div_mul_cancel (by grind)
    have ne : e.a ≠ e.b := by grind
    have ne' : (Quad.b : Quad V → V) ≠ Quad.a :=
      fun h => ne (congrFun h.symm e)
    have w : x e.b - x e.a ≠ 0 := by grind
    rcases stem with rfl|rfl
    · simp only [if_true] at mul ⊢
      grind
    · simp only [if_neg ne] at mul
      rw [if_neg ne']
      grind

theorem revisit_neighbor (gr : FrameGraph S E (point x y)) (gap : Gap dots E x)
    (bd : ∀ i ∈ S, Box R (x i)) (hp : 0 < η) (rp : 0 < R)
    (stem : slot = Quad.a ∨ slot = Quad.b) (he : e ∈ E) (hf : f ∈ E)
    (h : revisit E Z x (η/(2*R)) k slot e f) :
    neighbor dots x (fun _ => 1) η slot (ordinal E Z slot) k e f := by
  obtain ⟨eq,w,p,z⟩ := h
  refine ⟨eq,w,?_⟩
  obtain ⟨lo,uu⟩ := revisit_eq gr gap bd hp rp stem he
  obtain ⟨lo',uu'⟩ := revisit_eq gr gap bd hp rp stem hf
  rw [eq] at lo' uu'
  unfold Close
  grind

theorem return_mass (gr : FrameGraph S E (point x y)) (gap : Gap dots E x)
    (bd : ∀ i ∈ S, Box R (x i)) (hp : 0 < η) (rp : 0 < R) :
    (k*k) * count E (returns E Z x (η/(2*R)) k Q) ≤
      (Q*Q) * contacts dots E x (fun _ => 1) η (ordinal E Z Quad.a) (ordinal E Z Quad.b) k := by
  unfold contacts
  rw [count_total, ← total_const, ← total_const]
  refine total_mono _ ?_
  intro e he
  unfold yes
  split
  · rename_i h
    have a := Nat.le_trans h.1 (Nat.mul_le_mul_left Q
      (count_mono E (fun _ hf => revisit_neighbor gr gap bd hp rp (.inl rfl) he hf)))
    have b := Nat.le_trans h.2 (Nat.mul_le_mul_left Q
      (count_mono E (fun _ hf => revisit_neighbor gr gap bd hp rp (.inr rfl) he hf)))
    have := Nat.mul_le_mul a b
    rw [Nat.mul_one, Nat.mul_mul_mul_comm]
    exact this
  · rw [Nat.mul_zero]; exact Nat.zero_le _

theorem Cages.recurrent (c : Cages V K) (bar : Barrier V K) (cp : Supremum K)
    (D Q : Nat) (hd : 0 < D) (hq : 0 < Q) :
    ∃ m : Nat, 0 < m ∧ ∀ R : K, 0 < R → ∃ ε : K, 0 < ε ∧
      ∀ {S : List V} {E : List (Quad V)} {x y : V → K} {Z : Quad V → K × K} {k : Nat},
        m ≤ k → m ≤ S.length → S.length*S.length ≤ D*E.length →
        FrameGraph S E (point x y) → ThinLines S (point x y) →
        Shines E x y Z → Gap dots E x → (∀ i ∈ S, Box R (x i)) →
        2*Q*count E (returns E Z x ε k Q) ≤ E.length := by
  let J := 32*D*Q*(Q*Q)
  have jp : 0 < J := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) hq) (Nat.mul_pos hq hq)
  obtain ⟨m,t⟩ := c.forbid bar cp J jp
  refine ⟨m+1,by omega,?_⟩
  intro R rp
  obtain ⟨η,hp,w⟩ := t R rp
  have id : η/(2*R)*(2*R) = η := Field.div_mul_cancel (by grind)
  have ep : 0 < η/(2*R) := by
    by_cases h : η/(2*R) ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 2*R by grind)
      grind
    · grind
  refine ⟨η/(2*R),ep,?_⟩
  intro S E x y Z k hk sn dense gr thin sh gap bd
  have p := w (Z:=Z) (by omega) gr thin sh gap bd (fun _ => 1) (fun _ => by grind) k (by omega)
  have a := return_mass (Z:=Z) (k:=k) (Q:=Q) gr gap bd hp rp
  have g := Nat.le_trans p (Nat.mul_le_mul_left ((4*k)^2)
    (show S.length^2 ≤ D*E.length by rw [Nat.pow_two]; exact dense))
  let M := 16*D*(k*k)
  have pm : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hd)
    (Nat.mul_pos (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_left _ pm
  have r := Nat.mul_le_mul_left (32*D*Q) a
  rw [Nat.pow_two] at g
  unfold M J at *
  grind

end
end Array101.Hol.Physical
#print axioms Array101.Hol.Physical.Cages.recurrent
