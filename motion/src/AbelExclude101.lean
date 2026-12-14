import AbelPhysical101
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}

open Aperture101.Net CapChart101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open CapBall101 (convert Reorder)
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {x y : V → K} {l : List (CapAD101.Quad V)} {Z : CapAD101.Quad V → K × K}
  {Curve : (V → Prop) → Prop}


/-- The two physical facts used from Geometry101: interpolation with
continuation on the 40-grid and the no-five tail.  Crucially, no groups
or density parameters are among their a priori inputs. -/
def Supplies (V K : Type) [Field K] : Prop :=
  ∀ D : Nat, 0 < D → ∃ M : Nat,
    ∀ {s : List V} {l : List (CapAD101.Quad V)} {x y : V → K} {role : V → Role},
      M < s.length → FrameGraph s l (point x y) → ThinLines s (point x y) →
      (∀ e ∈ l, (convert e).Aligned role) →
      ∃ Curve, Produce l dots 40 Curve ∧
        ∀ R, Curve R → D * pair l dots R < s.length*s.length

def Alphabet := ∀ d : Nat, 0 < d → Nonempty (HJ 39 d)

def NoCode (V K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat,
    ∀ {s : List V} {l : List (CapAD101.Quad V)} {x y : V → K} {Z : CapAD101.Quad V → K × K},
    ∀ {G : Type} [IntModule G] {a b c : V → G},
      N < s.length → FrameGraph s l (point x y) → ThinLines s (point x y) →
      Shines l x y Z → Gap dots l x →
      (∀ e ∈ l, a e.a + b e.b = c e.c) →
      (∀ e ∈ l, ∀ f ∈ l, c e.c = c f.c → e.c = f.c) →
      d*l.length < s.length*s.length

theorem ratePositive (m : Nat) (pd : 0 < d) : 0 < rate d m := by
  have sh (k : Nat) (hk : 0 < k) : 0 < shade k :=
    Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.mul_pos (by decide) hk)
  let j := shade (shade d)
  have hj : 0 < j := sh _ (sh _ pd)
  have hf : 0 < frontier j := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hj)
  have hp : 0 < priceAt d := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.mul_pos (by decide) hj) (Nat.mul_pos (by decide) hf))
  have hs : 0 < slopeAt d := Nat.add_pos_left (Nat.succ_pos _) _
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hs)) hp)

theorem exclude (dhj : Alphabet) (geom : Supplies V K) : NoCode V K := by
  intro d pd
  obtain ⟨hj⟩ := dhj _ (ratePositive 39 pd)
  let D := shade (fee d 39 hj)
  obtain ⟨M,bound⟩ := geom (D+1) (Nat.succ_pos _)
  refine ⟨start d 39 hj + M,?_⟩
  intro s l x y Z G i a b c size fr thin sh gap add faith
  obtain ⟨role,aligned⟩ := bindRoles gap
  obtain ⟨Curve,draw,tail⟩ := bound (by omega) fr thin aligned
  apply Nat.lt_of_not_ge
  intro dense
  obtain ⟨R,ok,full⟩ := actualCurve hj pd fr sh gap add faith (by omega) dense draw
  exact Nat.not_lt_of_ge full
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ D)) (tail _ ok))

end
end Array101.Abel

#print axioms Array101.Abel.exclude