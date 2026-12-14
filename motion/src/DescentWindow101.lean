import DescentCore101

/-! Convert the original finite input (with exact natural counters) into an
iteration model. The input lemmas are stated separately; only subfamilies
of the current optimizer are passed to the cost estimate. -/
namespace Array101.Down
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- `W` indexes systems, `T E` indexes drawings. -/
structure Window (W R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (β e : R) where
  sub : W → W → Prop
  refl : ∀ F, sub F F
  trans : ∀ {F G E}, sub G F → sub F E → sub G E
  count : W → Nat
  vert : W → Nat
  area : W → R
  valid : W → Prop
  restrict : ∀ {F E}, valid E → sub F E → valid F
  mono : ∀ {F E}, sub F E → area F ≤ area E
  nonneg : ∀ F, 0 ≤ area F
  base : ∀ F, valid F → (count F : R) ≤ area F
  cap : ∀ F, area F ≤ (vert F : R)^2
  large : W → Prop
  promote : ∀ F, valid F → 0 < count F → β * area F ≤ (count F : R) → large F
  population : ∀ F, large F → β^3*(vert F : R)^2 ≤ 16*area F
  optimal : W → Prop
  select : ∀ E, ∃ F, sub F E ∧ optimal F ∧
    (count E : R) - β*area E ≤ (count F : R) - β*area F
  T : W → Type
  tags : ∀ F, T F → Nat
  few : ∀ j : Nat, ∃ N : Nat, ∀ F (P : T F),
    valid F → N ≤ vert F → j * tags F P ≤ (vert F)^2
  cost : ∀ F (P : T F), large F → optimal F → ∀ B L : R, 0 < B →
    (∀ G, sub G F → (count G : R) ≤ B * area G + L) →
    (count F : R) < B*(1-e)*area F + L*(tags F P : R)

namespace Window
variable {R W : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {β d e : R}
variable (P : Window W R β e)

def Redraw (E : W) (M : Nat) : Prop :=
  ∀ F, P.sub F E → M ≤ P.vert F → P.large F → P.optimal F → Nonempty (P.T F)

theorem hereditary {E F : W} {M : Nat} (s : P.sub F E)
    (r : P.Redraw E M) : P.Redraw F M :=
  fun G h => r G (P.trans h s)

def Arch (R : Type) [CommRing R] [LE R] [LT R] :=
  ∀ a b : R, 0 < a → ∃ n : Nat, b < a*(n : R)

def model (M : Nat) (arch : Arch R) : Model W R β e where
  count F := (P.count F : R)
  area := P.area
  good E := P.valid E ∧ P.Redraw E M
  optimal := P.optimal
  nonneg E _ := P.nonneg E
  base E h := P.base E h.1
  select E h := by
    obtain ⟨F,s,o,b⟩ := P.select E
    exact ⟨F,⟨P.restrict h.1 s,P.hereditary s h.2⟩,o,P.mono s,b⟩
  focus J jp := by
    obtain ⟨j,big⟩ := arch 1 J OrderedRing.zero_lt_one
    obtain ⟨N,few⟩ := P.few j
    refine ⟨(((max M N)^2 : Nat) : R),OrderedRing.natCast_nonneg,?_⟩
    intro F h o gt rich
    have c : (max M N)^2 < P.count F := OrderedRing.lt_of_natCast_lt_natCast _ _ gt
    have u : (P.count F : R) ≤ (P.vert F : R)^2 := Std.le_trans (P.base F h.1) (P.cap F)
    rw [← Semiring.natCast_pow] at u
    have z : P.count F ≤ (P.vert F)^2 := OrderedRing.le_of_natCast_le_natCast _ _ u
    have mv : max M N ≤ P.vert F := by
      have w := Nat.lt_of_lt_of_le c z
      exact Nat.le_of_not_gt fun t => Nat.not_le_of_gt w (Nat.pow_le_pow_left (Nat.le_of_lt t) _)
    have g := P.promote F h.1 (by omega) rich
    obtain ⟨A⟩ := h.2 F (P.refl F) (by omega) g o
    have fee : ((j * P.tags F A : Nat) : R) ≤ (((P.vert F)^2 : Nat) : R) :=
      OrderedRing.natCast_le_natCast_of_le _ _ (few F A h.1 (by omega))
    rw [Semiring.natCast_mul,Semiring.natCast_pow] at fee
    have ff := OrderedRing.mul_le_mul_of_nonneg_right
      (show J ≤ (j : R) by grind) (OrderedRing.natCast_nonneg (R := R) (a := P.tags F A))
    refine ⟨(P.tags F A : R),(P.vert F : R)^2,Std.le_trans ff fee,P.population F g,?_⟩
    intro B L pos _ prior
    exact P.cost F A g o B L pos (fun G s =>
      prior G ⟨P.restrict h.1 s,P.hereditary s h.2⟩)

theorem bound (M : Nat) (arch : Arch R) (bp : 0 < β) (en : 0 ≤ e)
    (dp : 0 < d) (step : 2*d ≤ β*e) :
    ∃ L : R, 0 ≤ L ∧ ∀ E, P.valid E → P.Redraw E M →
      (P.count E : R) ≤ β * P.area E + L := by
  have scale (L : R) (ln : 0 ≤ L) : ∃ J : R, 0 < J ∧ 16*L ≤ β^3*d*J := by
    have b3 : 0 < β^3 := by
      have := OrderedRing.mul_pos (OrderedRing.mul_pos bp bp) bp
      grind
    obtain ⟨j,gt⟩ := arch (β^3*d) (16*L) (OrderedRing.mul_pos b3 dp)
    have j0 : 0 < j := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h,Semiring.natCast_zero] at gt
      grind
    exact ⟨(j : R),OrderedRing.pos_natCast_of_pos _ j0,Preorder.le_of_lt gt⟩
  let ramp (n : Nat) := β + d*(n : R)
  have first : ramp 0 = β := by unfold ramp; rw [Semiring.natCast_zero]; grind
  have next (n : Nat) : ramp (n+1) = ramp n + d := by
    unfold ramp
    rw [Semiring.natCast_succ]
    grind
  obtain ⟨n,big⟩ := arch d 1 dp
  have top : 1 ≤ ramp n := by unfold ramp; grind
  obtain ⟨L,ln,u⟩ := (P.model M arch).descend bp en dp step scale ramp first next ⟨n,top⟩
  exact ⟨L,ln,fun E v h => u E ⟨v,h⟩⟩

theorem obstacle {m D k v : Nat} {L A : R}
    (bp : 0 < β) (hd : 0 < D) (tune : β*(12288*(D : R)) = 1)
    (cost : (k : R) ≤ β*A + L) (cap : A ≤ (v : R)^2)
    (small : v ≤ 16*m) (rich : m^2 ≤ 24*D*k) : (m : R)^2 ≤ 48*(D : R)*L := by
  have hm : (((m^2 : Nat) : R)) ≤ (((24*D*k : Nat) : R)) :=
    OrderedRing.natCast_le_natCast_of_le _ _ rich
  have hv : (((v^2 : Nat) : R)) ≤ ((((16*m)^2 : Nat) : R)) :=
    OrderedRing.natCast_le_natCast_of_le _ _ (Nat.pow_le_pow_left small _)
  simp only [Semiring.natCast_pow,Semiring.natCast_mul] at hm hv
  rw [← Semiring.ofNat_eq_natCast 24] at hm
  rw [← Semiring.ofNat_eq_natCast 16] at hv
  have pd : 0 < (D : R) := OrderedRing.pos_natCast_of_pos _ hd
  have u := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans cap hv) (Preorder.le_of_lt bp)
  have z := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans cost
    (show β*A + L ≤ β*(16*(m : R))^2 + L by grind)) (Preorder.le_of_lt pd)
  have h := congrArg (fun a => a * (m : R)^2) tune
  grind

/-- The family cannot stay redrawable at unbounded scales. -/
theorem exclude (M : Nat) (arch : Arch R) (bp : 0 < β) (en : 0 ≤ e)
    (dp : 0 < d) (step : 2*d ≤ β*e) {D : Nat} (hd : 0 < D)
    (tune : β*(12288*(D : R)) = 1) :
    ∃ N : Nat, ∀ m ≥ N, ∀ E, P.valid E → P.vert E ≤ 16*m →
      m^2 ≤ 24*D*P.count E → ¬ P.Redraw E M := by
  obtain ⟨L,_,cap⟩ := P.bound M arch bp en dp step
  obtain ⟨n,big⟩ := arch 1 (48*(D : R)*L) OrderedRing.zero_lt_one
  refine ⟨n,?_⟩
  intro m hm E good small rich draw
  have l := obstacle bp hd tune (cap E good draw) (P.cap E) small rich
  have g : n ≤ m^2 := Nat.le_trans hm (Nat.le_self_pow (by decide) m)
  have q := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ g
  rw [Semiring.natCast_pow] at q
  grind

end Window
end Array101.Down
#print axioms Array101.Down.Window.hereditary
#print axioms Array101.Down.Window.model
#print axioms Array101.Down.Window.bound
#print axioms Array101.Down.Window.obstacle
#print axioms Array101.Down.Window.exclude
