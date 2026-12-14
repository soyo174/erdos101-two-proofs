import ApertureSequence101

/- The counting part of the real entry theorem. No algebra on lines. -/
namespace Entry101
open Lean.Grind CapSupply101
attribute [local instance] Ring.intCast Semiring.natCast

theorem of_frequent {V E K : Type}
    [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {δ : K} {D : Nat} (pos : 0 < D) (large : 1 ≤ (D:K)*δ)
    (freq : ∀ N : Nat, ∃ o : Original V E K, N ≤ o.s.length ∧
      δ*(o.s.length:K)^2 < (o.lines.length:K)) :
    Aperture101.Net.Inputs V E K := by
  refine ⟨D,pos,?_⟩
  intro N
  obtain ⟨o,size,dense⟩ := freq N
  refine ⟨o,size,?_⟩
  apply OrderedRing.le_of_natCast_le_natCast (R:=K)
  rw [Semiring.natCast_pow,Semiring.natCast_mul]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right large
    (show 0 ≤ (o.s.length:K)^2 from by
      rw [Semiring.pow_two]
      exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg OrderedRing.natCast_nonneg)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show δ*(o.s.length:K)^2 ≤ (o.lines.length:K) from by grind)
    (OrderedRing.natCast_nonneg (a:=D) (R:=K))
  rw [Semiring.one_mul,Semiring.mul_assoc] at h₁
  exact Std.le_trans h₁ h₂

end Entry101
