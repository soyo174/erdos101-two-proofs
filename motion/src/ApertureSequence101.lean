import ApertureLabels101
namespace Aperture101.Net
open Lean.Grind CapSupply101 CapVal101 CapViewAD101
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {F V E : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

def Inputs (V E F : Type) [Field F] :=
  ∃ D : Nat, 0 < D ∧ ∀ N : Nat, ∃ o : Original V E F,
    N ≤ o.s.length ∧ o.s.length^2 ≤ D*o.lines.length

def Stacks (V F : Type) [Field F] [LE F] :=
  ∃ B A : Nat, 0 < B ∧ 0 < A ∧ ∀ m : Nat,
    ∃ (l : List V) (u : List (CapAD101.Quad V)) (x y : V → F) (Z : CapAD101.Quad V → F×F),
      m ≤ l.length ∧ l.length^2 ≤ B*u.length ∧
      FrameGraph l u (point x y) ∧ ThinLines l (point x y) ∧
      Shines u x y Z ∧ Gap dots u x ∧ ∀ i ∈ l, Box (A:F) (x i)

theorem infinitely_many (h : Inputs V E F) : Stacks V F := by
  obtain ⟨D,hD,supply⟩ := h
  obtain ⟨B,A,N,b,a,step⟩ := normalized (V:=V) (E:=E) (F:=F) D hD
  refine ⟨B,A,b,a,?_⟩
  intro m
  obtain ⟨o,hp,hs⟩ := supply (N+1+B*(m*m))
  rw [Nat.pow_two] at hs
  obtain ⟨l,u,X,Y,Z,_,_,large,area,density,geo⟩ := step o (by omega) hs
  have lim : m ≤ l.length := by
    apply Nat.le_of_not_gt
    intro v
    have v' := Nat.le_of_lt v
    have e := Nat.le_trans large (Nat.mul_le_mul_left _
      (Nat.le_trans area (Nat.mul_le_mul v' v')))
    have tiny := Nat.le_mul_of_pos_left o.s.length (show 0 < o.s.length by omega)
    omega
  exact ⟨l,u,X,Y,Z,lim,by rwa [Nat.pow_two],geo⟩
end Aperture101.Net
