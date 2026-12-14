import ApertureScale101
/- Fold the unbounded fourth abscissa into a fixed bounded chart. Work
only on the part of the vertex list with denominator strictly positive. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

variable {J R o p t u X Y : F}

def warp (J R t : F) := 12*J*t/(2*J*R+t)

theorem form (jp : 1 ≤ J) (rp : 0 < R) (lo : -(J*R) ≤ t) :
    0 < 2*J*R+t ∧ warp J R t * (2*J*R+t) = 12*J*t ∧ Box (12*J) (warp J R t) := by
  have jp' : 0 < J := by grind
  have u := OrderedRing.mul_pos jp' rp
  have w := OrderedRing.mul_nonneg (show 0 ≤ J by grind) (show 0 ≤ t+J*R by grind)
  have pp : 0 < 2*J*R+t := by grind
  have q : warp J R t * (2*J*R+t) = 12*J*t :=
    Field.div_mul_cancel (show 2*J*R+t ≠ 0 by grind)
  have u' := OrderedRing.mul_pos jp' u
  refine ⟨pp,q,?_,?_⟩
  · apply Classical.byContradiction;intro bad
    have h := OrderedRing.mul_lt_mul_of_pos_right (show warp J R t < -(12*J) by grind) pp
    grind
  · apply Classical.byContradiction;intro bad
    have h := OrderedRing.mul_lt_mul_of_pos_right (show 12*J < warp J R t by grind) pp
    grind

theorem diff (jp : 1 ≤ J) (rp : 0 < R) (t1 : -(J*R) ≤ t) (u1 : -(J*R) ≤ u) :
    (warp J R u - warp J R t)*((2*J*R+t)*(2*J*R+u)) = 24*J*J*R*(u-t) := by
  have a := (form jp rp t1).2.1
  have b := (form jp rp u1).2.1
  have c := congrArg (fun z => z*(2*J*R+u)) a
  have d := congrArg (fun z => z*(2*J*R+t)) b
  grind

theorem warp_one (jp : 1 ≤ J) (rp : 0 < R) (t1 : -(J*R) ≤ t)
    (t2 : t ≤ J*R) (inc : R ≤ u-t) : warp J R t + 2 ≤ warp J R u := by
  have u1 : -(J*R) ≤ u := by grind
  have id := diff jp rp t1 u1
  have w := (form jp rp t1).1
  have w' := (form jp rp u1).1
  have prod := OrderedRing.mul_pos w w'
  have a : 2*J*R+t ≤ 3*J*R := by grind
  have b : 2*J*R+u ≤ 4*J*(u-t) := by
    have c := OrderedRing.mul_le_mul_of_nonneg_left inc (show 0 ≤ J by grind)
    have d := OrderedRing.mul_le_mul_of_nonneg_right jp (show 0 ≤ u-t by grind)
    grind
  have c := OrderedRing.mul_le_mul_of_nonneg_right a (show 0 ≤ 2*J*R+u by grind)
  have d := OrderedRing.mul_le_mul_of_nonneg_left b (show 0 ≤ 3*J*R by grind)
  apply Classical.byContradiction; intro no
  have e := OrderedRing.mul_lt_mul_of_pos_right (show warp J R u - warp J R t < 2 by grind) prod
  grind

def input (x p o : F) := o*(x-p)
def forward (J R p o : F) (l : F×F) : F×F :=
  let a := (l.1*p+l.2)/(2*J*R)
  ((o*l.1-a)/(12*J),a)
def backward (J R p o : F) (l : F×F) : F×F :=
  let m := o*(12*J*l.1+l.2)
  (m,2*J*R*l.2-p*m)

theorem inverse (jp : 1 ≤ J) (rp : 0 < R) (sg : o=1 ∨ o= -1) (l : F×F) :
    backward J R p o (forward J R p o l) = l := by
  let a := (l.1*p+l.2)/(2*J*R)
  have pos := OrderedRing.mul_pos (show 0 < 2*J by grind) rp
  have id : a * (2*J*R) = l.1*p+l.2 := Field.div_mul_cancel (show 2*J*R ≠ 0 by grind)
  have eq := Field.div_mul_cancel (x:=o*l.1-a) (show 12*J ≠ 0 by grind)
  have m : o*(12*J*((o*l.1-a)/(12*J))+a) = l.1 := by grind
  have b : 2*J*R*a-p*l.1 = l.2 := by grind
  unfold backward forward
  apply Prod.ext
  · exact m
  · change 2*J*R*a-p*(o*(12*J*((o*l.1-a)/(12*J))+a)) = l.2
    rw [m]; exact b

theorem on_back (jp : 1 ≤ J) (rp : 0 < R)
    (lo : -(J*R) ≤ input X p o) (l : F×F) :
    Y/(2*J*R+input X p o) = l.1*warp J R (input X p o)+l.2 ↔
      Y = (backward J R p o l).1*X+(backward J R p o l).2 := by
  let t := input X p o
  let d := 2*J*R+t
  have nd : d ≠ 0 := by have z : 0 < d := (form jp rp lo).1;grind
  have f : (l.1*warp J R t+l.2)*d =
      (backward J R p o l).1*X+(backward J R p o l).2 := by
    have v : warp J R t*d = 12*J*t := (form jp rp lo).2.1
    have mul := congrArg (fun z => l.1*z) v
    unfold d t input backward at *
    dsimp only at *
    grind
  change Y/d = l.1*warp J R t+l.2 ↔ _
  rw [←f]
  have div := Field.div_mul_cancel (x:=Y) nd
  constructor
  · intro eq;rw [←eq];exact div.symm
  · intro eq
    have stage : (Y/d-(l.1*warp J R t+l.2))*d = 0 := by grind
    grind

theorem on_front (jp : 1 ≤ J) (rp : 0 < R) (sg : o=1 ∨ o= -1)
    (lo : -(J*R) ≤ input X p o) (l : F×F) :
    Y/(2*J*R+input X p o) = (forward J R p o l).1*warp J R (input X p o)+(forward J R p o l).2
      ↔ Y = l.1*X+l.2 := by
  rw [on_back jp rp lo, inverse jp rp sg]

theorem warp_injective (jp : 1 ≤ J) (rp : 0 < R)
    (t1 : -(J*R) ≤ t) (u1 : -(J*R) ≤ u) (eq : warp J R u = warp J R t) : u = t := by
  have id := diff jp rp t1 u1
  have jp' : 0 < J := by grind
  have x := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < 24*J by grind) jp') rp
  rw [eq] at id
  have z : 24*J*J*R ≠ 0 := by grind
  have q : 24*J*J*R*(u-t) = 0 := by grind
  grind

def Clear (s : List V) (x y : V → F) :=
  (∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j) ∧
  ∀ l : F × F, (part s (On x y l)).length ≤ 4

def xW (J R p o : F) (x : V → F) := fun i => warp J R (input (x i) p o)
def yW (J R p o : F) (x y : V → F) := fun i => y i/(2*J*R+input (x i) p o)

variable {s w : List V} {x y : V → F}

theorem Clear.warped (c : Clear s x y) (jp : 1 ≤ J) (rp : 0 < R)
    (sg : o=1 ∨ o= -1) (sub' : w ⊆ s) (wn : w.Nodup)
    (lo : ∀ i ∈ w, -(J*R) ≤ input (x i) p o) :
    Clear w (xW J R p o x) (yW J R p o x y) := by
  constructor
  · intro i hi j hj eq
    have v := warp_injective jp rp (lo _ hj) (lo _ hi) eq
    apply c.1 _ (sub' hi) _ (sub' hj)
    unfold input at v;grind
  · intro l
    have m : part w (On (xW J R p o x) (yW J R p o x y) l) ⊆
        part s (On x y (backward J R p o l)) := by
      intro i hi
      obtain ⟨wi,h⟩ := mem.mp hi
      exact mem.mpr ⟨sub' wi,(on_back jp rp (lo _ wi) l).mp h⟩
    exact Nat.le_trans ((cell wn).length_le_of_subset m) (c.2 _)

theorem input_bounded (sg : o=1 ∨ o= -1) (b : rad (t-p) ≤ J) :
    -(J) ≤ input t p o ∧ input t p o ≤ J := by
  unfold rad at b
  unfold input
  rcases sg with rfl|rfl <;> grind

theorem input_apart (sg : o=1 ∨ o= -1) (b : J ≤ rad (t-u)) (c : R ≤ J) (p : F) :
    R ≤ input u p o - input t p o ∨ R ≤ input t p o - input u p o := by
  unfold rad at b
  unfold input
  rcases sg with rfl|rfl <;> grind

theorem mark_lift {q : Quad V} {g a : E → F} {e : E}
    (mark : Chosen s x y g a e q) (c : Corridor x J p R o q)
    (jp : 1 ≤ J) (rp : 0 < R) (sg : o=1 ∨ o= -1) :
    (∀ i ∈ q.list, -(J*R) ≤ input (x i) p o) ∧
    ∀ i ∈ q.list, ∀ j ∈ q.list, i ≠ j →
      xW J R p o x i + 2 ≤ xW J R p o x j ∨ xW J R p o x j + 2 ≤ xW J R p o x i := by
  obtain ⟨⟨d,b⟩,z⟩ := c
  have jp' : 0 < J := by grind
  have non := OrderedRing.mul_pos jp' rp
  have cap (i) (hi : i ∈ q.list) : -(J*R) ≤ input (x i) p o ∧
      (input (x i) p o ≤ J*R ∨ i = q.U) := by
    by_cases last : i=q.U
    · subst i; unfold input;grind
    · have close := b i (by simp [Quad.list] at hi ⊢;grind)
      obtain ⟨l,r⟩ := input_bounded sg close
      exact ⟨l,.inl r⟩
  refine ⟨fun _ h => (cap _ h).1,?_⟩
  intro i hi j hj ne
  obtain ⟨i1,i2⟩ := cap _ hi
  obtain ⟨j1,j2⟩ := cap _ hj
  have sep := mark.lower _ hi _ hj ne
  have either := input_apart sg sep d p
  rcases either with a|a
  · exact .inl (warp_one jp rp i1 (by grind) a)
  · exact .inr (warp_one jp rp j1 (by grind) a)

end
end Aperture101.Net
