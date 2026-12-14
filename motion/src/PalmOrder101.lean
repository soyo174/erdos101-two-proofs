import HolonomyCubic101
/-! Five marginal errors control threshold mixing in four ordered roles. -/
namespace Array101.OrderCut
open Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} {R : V → V → Prop} {a b c d : List V}

structure Consistent (R : V → V → Prop) : Prop where
  yes : ∀ {x y z}, R x y → R y z → R x z
  no : ∀ {x y z}, ¬ R x y → ¬ R y z → ¬ R x z

theorem pointwise (h : Consistent R) (i j k l : V) :
    yes (R i k)*yes (¬R j l) +
    yes (R i k)*yes (R i l) + yes (R j l)*yes (R i l) + yes (R j l) +
    yes (R j k)*yes (R i j) + yes (R j k)*yes (R k l) ≤
    yes (R i k)*yes (R i j) + yes (R j l)*yes (R k l) + yes (R i l) +
    yes (R j k)*yes (R j l) + yes (R j k)*yes (R i k) := by
  have A := @h.yes i j k
  have B := @h.yes j k l
  have C := @h.no i j k
  have D := @h.no j k l
  unfold yes
  grind

def many (a b c d : List V) (H : V → V → V → V → Nat) :=
  total a (fun i => total b (fun j => total c (fun k => total d (H i j k))))

theorem plus (a b c d : List V) (H F : V → V → V → V → Nat) :
    many a b c d (fun i j k l => H i j k l + F i j k l) = many a b c d H + many a b c d F := by
  simp only [many,total_plus]

theorem right (l : List V) (f : V → Nat) (z : Nat) :
    total l (fun i => f i * z) = total l f * z := by
  rw [Nat.mul_comm,← total_const]
  exact congrArg (total l) (funext fun _ => Nat.mul_comm ..)

def pairs (a b : List V) (R : V → V → Prop) :=
  total a (fun x => count b (R x))

def join (a b c : List V) (R S : V → V → Prop) :=
  total a (fun x => count b (R x)*count c (S x))

theorem charge0 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i j k l => yes (R i k)*yes (¬R j l)) =
      pairs a c R * pairs b d (fun j l => ¬R j l) := by
  unfold many
  rw [congrArg (total a) (funext fun i => total_flip b c (fun j k => total d (fun l => yes (R i k)*yes (¬R j l))))]
  simp only [pairs,count_total,total_const,right]
  <;> grind

theorem charge1 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i _ k l => yes (R i k)*yes (R i l)) =
      b.length * join a c d R R := by
  unfold many
  rw [congrArg (total a) (funext fun i => total_flip b c (fun j k => total d (fun l => yes (R i k)*yes (R i l))))]
  rw [congrArg (total a) (funext fun i => congrArg (total c) (funext fun k => total_flip b d (fun j l => yes (R i k)*yes (R i l))))]
  simp only [join,count_total,total_flat,total_const,right]
  <;> grind

theorem charge2 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i j _ l => yes (R j l)*yes (R i l)) =
      c.length * join d b a (flip R) (flip R) := by
  unfold many
  rw [congrArg (total a) (funext fun i => congrArg (total b) (funext fun j => total_flip c d (fun k l => yes (R j l)*yes (R i l))))]
  rw [congrArg (total a) (funext fun i => total_flip b d (fun j l => total c (fun k => yes (R j l)*yes (R i l))))]
  rw [total_flip a d (fun i l => total b (fun j => total c (fun k => yes (R j l)*yes (R i l))))]
  rw [congrArg (total d) (funext fun l => total_flip a b (fun i j => total c (fun k => yes (R j l)*yes (R i l))))]
  simp only [join,count_total,flip,total_flat,total_const,right]
  <;> grind

theorem charge3 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun _ j _ l => yes (R j l)) =
      a.length * c.length * pairs d b (flip R) := by
  unfold many
  rw [congrArg (total a) (funext fun i => congrArg (total b) (funext fun j => total_flip c d (fun k l => yes (R j l))))]
  rw [congrArg (total a) (funext fun i => total_flip b d (fun j l => total c (fun k => yes (R j l))))]
  rw [total_flip a d (fun i l => total b (fun j => total c (fun k => yes (R j l))))]
  rw [congrArg (total d) (funext fun l => total_flip a b (fun i j => total c (fun k => yes (R j l))))]
  simp only [pairs,count_total,flip,total_flat,total_const]
  <;> grind

theorem charge4 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i j k _ => yes (R j k)*yes (R i j)) =
      d.length * join b c a R (flip R) := by
  unfold many
  rw [total_flip a b (fun i j => total c (fun k => total d (fun l => yes (R j k)*yes (R i j))))]
  rw [congrArg (total b) (funext fun j => total_flip a c (fun i k => total d (fun l => yes (R j k)*yes (R i j))))]
  simp only [join,count_total,flip,total_flat,total_const,right]
  <;> grind

theorem charge5 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun _ j k l => yes (R j k)*yes (R k l)) =
      a.length * join c b d (flip R) R := by
  unfold many
  rw [congrArg (total a) (funext fun i => total_flip b c (fun j k => total d (fun l => yes (R j k)*yes (R k l))))]
  rw [total_flip a c (fun i k => total b (fun j => total d (fun l => yes (R j k)*yes (R k l))))]
  rw [congrArg (total c) (funext fun k => total_flip a b (fun i j => total d (fun l => yes (R j k)*yes (R k l))))]
  rw [congrArg (total c) (funext fun k => congrArg (total b) (funext fun j => total_flip a d (fun i l => yes (R j k)*yes (R k l))))]
  simp only [join,count_total,flip,total_flat,total_const,right]
  <;> grind

theorem charge6 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i j k _ => yes (R i k)*yes (R i j)) =
      d.length * join a c b R R := by
  unfold many
  rw [congrArg (total a) (funext fun i => total_flip b c (fun j k => total d (fun l => yes (R i k)*yes (R i j))))]
  simp only [join,count_total,total_flat,total_const,right]
  <;> grind

theorem charge7 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun _ j k l => yes (R j l)*yes (R k l)) =
      a.length * join d b c (flip R) (flip R) := by
  unfold many
  rw [congrArg (total a) (funext fun i => congrArg (total b) (funext fun j => total_flip c d (fun k l => yes (R j l)*yes (R k l))))]
  rw [congrArg (total a) (funext fun i => total_flip b d (fun j l => total c (fun k => yes (R j l)*yes (R k l))))]
  rw [total_flip a d (fun i l => total b (fun j => total c (fun k => yes (R j l)*yes (R k l))))]
  rw [congrArg (total d) (funext fun l => total_flip a b (fun i j => total c (fun k => yes (R j l)*yes (R k l))))]
  rw [congrArg (total d) (funext fun l => congrArg (total b) (funext fun j => total_flip a c (fun i k => yes (R j l)*yes (R k l))))]
  simp only [join,count_total,flip,total_flat,total_const,right]
  <;> grind

theorem charge8 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i _ _ l => yes (R i l)) =
      b.length * c.length * pairs d a (flip R) := by
  unfold many
  rw [congrArg (total a) (funext fun i => congrArg (total b) (funext fun j => total_flip c d (fun k l => yes (R i l))))]
  rw [congrArg (total a) (funext fun i => total_flip b d (fun j l => total c (fun k => yes (R i l))))]
  rw [total_flip a d (fun i l => total b (fun j => total c (fun k => yes (R i l))))]
  simp only [pairs,count_total,flip,total_flat,total_const]
  <;> grind

theorem charge9 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun _ j k l => yes (R j k)*yes (R j l)) =
      a.length * join b c d R R := by
  unfold many
  rw [total_flip a b (fun i j => total c (fun k => total d (fun l => yes (R j k)*yes (R j l))))]
  rw [congrArg (total b) (funext fun j => total_flip a c (fun i k => total d (fun l => yes (R j k)*yes (R j l))))]
  rw [congrArg (total b) (funext fun j => congrArg (total c) (funext fun k => total_flip a d (fun i l => yes (R j k)*yes (R j l))))]
  simp only [join,count_total,total_flat,total_const,right]
  <;> grind

theorem charge10 (R : V → V → Prop) (a b c d : List V) :
    many a b c d (fun i j k _ => yes (R j k)*yes (R i k)) =
      d.length * join c b a (flip R) (flip R) := by
  unfold many
  rw [congrArg (total a) (funext fun i => total_flip b c (fun j k => total d (fun l => yes (R j k)*yes (R i k))))]
  rw [total_flip a c (fun i k => total b (fun j => total d (fun l => yes (R j k)*yes (R i k))))]
  rw [congrArg (total c) (funext fun k => total_flip a b (fun i j => total d (fun l => yes (R j k)*yes (R i k))))]
  simp only [join,count_total,flip,total_flat,total_const,right]
  <;> grind

theorem charge (h : Consistent R) (a b c d : List V) :
    pairs a c R * pairs b d (fun j l => ¬R j l) +
    b.length * join a c d R R +
    c.length * join d b a (flip R) (flip R) +
    a.length * c.length * pairs d b (flip R) +
    d.length * join b c a R (flip R) +
    a.length * join c b d (flip R) R ≤
    d.length * join a c b R R +
    a.length * join d b c (flip R) (flip R) +
    b.length * c.length * pairs d a (flip R) +
    a.length * join b c d R R +
    d.length * join c b a (flip R) (flip R) := by
  have w := total_mono a (fun i _ => total_mono b (fun j _ => total_mono c
    (fun k _ => total_mono d (fun l _ => pointwise h i j k l))))
  simp only [total_plus] at w
  rw [← charge0, ← charge1, ← charge2, ← charge3, ← charge4, ← charge5, ← charge6, ← charge7, ← charge8, ← charge9, ← charge10]
  exact w

/-- Uniform weak discrepancy for conditionally sampled pair cuts, with
natural-number numerators. The extra factor on each side cancels the
missing label count in this pairing. -/
def test (a b c : List V) (R S : V → V → Prop) (e : Nat) :=
  ∀ (w : V → Nat) (L : Nat), (∀ i∈a, w i ≤ L) →
    c.length * total a (fun i => w i * count b (R i)) ≤
      b.length * total a (fun i => w i * count c (S i)) + L*e

theorem test.joined {S : V → V → Prop} {e : Nat} (h : test a b c R S e)
    (d : List V) (U : V → V → Prop) :
    c.length * join a d b U R ≤ b.length * join a d c U S + d.length*e :=
  h (fun i => count d (U i)) d.length (fun _ _ => List.length_filter_le ..)

theorem test.ones {S : V → V → Prop} {e : Nat} (h : test a b c R S e) :
    c.length * pairs a b R ≤ b.length * pairs a c S + e := by
  simpa only [pairs, Nat.one_mul] using h (fun _ => 1) 1 (fun _ _ => Nat.le_refl _)

/-- Only two ordered triples of roles are required. Uniformity of five
pair-marginals makes two independent threshold comparisons agree. -/
theorem rigid (h : Consistent R) {u v w x y : Nat}
    (t₁ : test a b d R R u)
    (t₂ : test d c a (flip R) (flip R) v)
    (t₃ : test d a b (flip R) (flip R) w)
    (t₄ : test b d a R (flip R) x)
    (t₅ : test c a d (flip R) R y) :
    pairs a c R * pairs b d (fun j l => ¬R j l) ≤
      c.length*u + b.length*v + c.length*w + c.length*x + b.length*y := by
  have z := charge h a b c d
  have z₁ := t₁.joined c R
  have z₂ := t₂.joined b (flip R)
  have z₃ := Nat.mul_le_mul_left c.length t₃.ones
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm c.length b.length,
    Nat.mul_comm c.length a.length] at z₃
  have z₄ := t₄.joined c R
  have z₅ := t₅.joined b (flip R)
  omega

end
end Array101.OrderCut
#print axioms Array101.OrderCut.rigid
