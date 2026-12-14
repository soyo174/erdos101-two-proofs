import ApertureSeparation101
import PalmChart101
/- From an implicit flat chart with CD separation to the precise PalmFlat uniform test. -/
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

open Array101.Abel.Palette Array101.Hol.Physical Array101.Abel
variable {F:Palette.Task K} {V:Type}

def InsidePlane (F:Palette.Task K) (P:Form K) (x₁ x₂ y₁ y₂ z₁ z₂:K) :=
  ∀x y z d,Focus F x y z d→Interior x₁ x₂ x ∧ Interior y₁ y₂ y ∧
    Interior z₁ z₂ z ∧ P.at3 x y z=0

def Separates (F:Palette.Task K) :=
  ∀x y z d x' y',Focus F x y z d→Focus F x' y' z d→x=x'

theorem gives_code (pl:Plane A P x₁ x₂ y₁ y₂ z₁ z₂ U Ux Y)
    (cp:Supremum K) (oa:Interior x₁ x₂ a) (ob:Interior y₁ y₂ b)
    (i:InsidePlane F P x₁ x₂ y₁ y₂ z₁ z₂) (u:Separates F) :
    FlatCode F (liftX U a b) (liftY U a b) (liftZ U Y a b) := by
  constructor
  · intro x y z d h
    obtain ⟨hx,hy,hz,t⟩:=i x y z d h
    rw [pl.unique x y z hx hy hz t]
    exact plus_row pl cp oa ob hx hz
  · intro x y z d x' y' z' h h' eq
    have m:=liftZ_one pl cp oa ob (i _ _ _ _ h).2.2.1 (i _ _ _ _ h').2.2.1 eq
    subst z'
    rw [u _ _ _ _ _ _ h h']
  intro x y z d x' y' z' d' h h' l m n
  obtain ⟨p,q,r,_⟩:=i _ _ _ _ h
  obtain ⟨p',q',r',_⟩:=i _ _ _ _ h'
  exact ⟨liftX_one pl cp oa ob p p' l,liftY_one pl cp oa ob q q' m,
    liftZ_one pl cp oa ob r r' n⟩

theorem flat_sparse (pl:Plane A P x₁ x₂ y₁ y₂ z₁ z₂ U Ux Y)
    (cp:Supremum K) (oa:Interior x₁ x₂ a) (ob:Interior y₁ y₂ b)
    (law:NoCode V K) (bar:Barrier V K) (cg:Cages V K)
    (i:InsidePlane F P x₁ x₂ y₁ y₂ z₁ z₂) (u:Separates F) :
    Avoid V F := (gives_code pl cp oa ob i u).avoid law bar cg cp
end
end Aperture101.Sundial
