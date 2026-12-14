import ApertureFlat101
/- Legal coefficients and a principal equation in a local box. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {A:Ultra}
    {x y z l r t a b c d e s w p q ε δ:K}
    {u v:Nat→K} {f g:K→K}
open Array101.Bend
variable {U Ux Y:K→K→K} {x₁ x₂ y₁ y₂ z₁ z₂:K} {P:Form K}

def Defined (S:K→Prop) : Form K → Prop
  | .lit x => S x
  | .var _ => True
  | .sub p q => Defined S p ∧ Defined S q
  | .mul p q => Defined S p ∧ Defined S q

variable {S:K→Prop} {Q:Form K}
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Defined.lit (s:S x) : Defined S (.lit x) := s
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Defined.var (i:Axis) : Defined S (.var i) := True.intro
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Defined.sub (p:Defined S P) (q:Defined S Q) : Defined S (.sub P Q) := And.intro p q
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Defined.mul (p:Defined S P) (q:Defined S Q) : Defined S (.mul P Q) := And.intro p q

def Principal (S:K→Prop) (P:Form K) (x y z:K) :=
  ∀Q:Form K, Defined S Q → Q.at3 x y z = 0 →
    ∃δ:K, 0<δ ∧ ∀u v w, Box δ (u-x) → Box δ (v-y) → Box δ (w-z) →
      P.at3 u v w = 0 → Q.at3 u v w = 0
end
end Aperture101.Sundial
