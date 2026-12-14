import ApertureLatitude101
/- When the cross ratio is universally known, no one angle is universally known. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}
open Array101.Hol Array101.Hol.Physical
open Net (dots Shines)
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}

variable {a:List Key→K} {w:List Key} {ε:K}

open Trace Drift
variable {S:K→Prop} {x y c d:K} {l:List K} {m:Nat} {X Y:Nat→K}

variable {q:Role} {cp:Supremum K} {seed:Nat→List (Meter V K)}
    {f g h:Meter V K} {M:List (Meter V K)}

variable {t b c₁ c₂ c₃ κ α β γ:K} {v:Role→K}
variable {L:Nat→List K}

structure CrossValue (a b c d t:K) : Prop where
  ab : a≠b
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d
  cd : c≠d
  rel : t*((b-a)*(d-c))=(c-a)*(d-b)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem CrossValue.away (h:CrossValue α β γ d t) : t-1≠0 := by
  have b:=h.bc
  have c:=h.ad
  have r:=h.rel
  intro q
  have y:t=1 := by grind
  rw [y] at r
  have : (γ-β)*(d-α)=0 := by grind
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem CrossValue.rotate (h:CrossValue α β γ d t) :
    CrossValue β γ d α (t*(t-1)⁻¹) := by
  refine ⟨h.bc,h.bd,h.ab.symm,h.cd,h.ac.symm,h.ad.symm,?_⟩
  have s:=h.rel
  have e:(t-1)*((β-α)*(d-γ))=(γ-β)*(d-α) := by grind
  have l:(γ-β)*(α-d) = -(t-1)*((β-α)*(d-γ)) := by grind
  rw [l]
  have g:=Field.inv_mul_cancel h.away
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem CrossValue.weights (h:CrossValue α β γ d t) :
    (1-t)*(d-α)⁻¹+t*(d-β)⁻¹=(d-γ)⁻¹ ∧
    α*((1-t)*(d-α)⁻¹)+β*(t*(d-β)⁻¹)=γ*(d-γ)⁻¹ ∧
    (d-γ)⁻¹≠0 := by
  have na:d-α≠0 := by have:=h.ad;grind
  have nb:d-β≠0 := by have:=h.bd;grind
  have nc:d-γ≠0 := by have:=h.cd;grind
  have fa:=Field.inv_mul_cancel na
  have fb:=Field.inv_mul_cancel nb
  have fc:=Field.inv_mul_cancel nc
  have r:=h.rel
  have l : ((1-t)*(d-α)⁻¹+t*(d-β)⁻¹)*((d-α)*(d-β))=(d-β)+t*(β-α) := by grind
  have e : ((d-β)+t*(β-α))*(d-γ)=(d-α)*(d-β) := by grind
  have g : (1-t)*(d-α)⁻¹+t*(d-β)⁻¹=(d-γ)⁻¹ := by grind
  exact ⟨g,by grind,by grind⟩

def crossRatio (v:Role→K) := ((v .C-v .A)*(v .D-v .B))/((v .B-v .A)*(v .D-v .C))

theorem Person.meets (s:Person A R z v t) :
    CrossValue (v .A) (v .B) (v .C) (v .D) (crossRatio v) := by
  have a:=s.left
  have b:=s.middle
  have c:=s.right
  have l:v .B-v .A≠0 := by grind
  have m:v .D-v .C≠0 := by grind
  exact ⟨by grind,by grind,by grind,by grind,by grind,by grind,
    Field.div_mul_cancel (by grind)⟩

def publicAt (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra) (z:Nat→Quad V)
    (x:K) := ∀q:Role,knows cp seed A z q x

theorem public_closed (cp:Supremum K) (seed:Nat→List (Meter V K)) (A:Ultra)
    (z:Nat→Quad V) : Base (publicAt cp seed A z) := by
  have b:=known_base cp seed A z
  exact ⟨fun q=>(b q).zero,fun q=>(b q).one,fun m n q=>(b q).sub (m q) (n q),
    fun m n q=>(b q).mul (m q) (n q),fun m e q=>(b q).inv (m q) e⟩

theorem Compass.globally (m:Compass cp seed A S R z v t) (i:Dep S x) :
    publicAt cp seed A z x := fun q=>known_below (m.foundation q) x i

theorem Compass.miss (m:Compass cp seed A S R z v t) (k:Nat)
    (h:CrossValue (v (spinRole k .A)) (v (spinRole k .B)) (v (spinRole k .C))
      (v (spinRole k .D)) κ)
    (u:publicAt cp seed A z κ) :
    ¬publicAt cp seed A z (v (spinRole k .D)) := by
  intro d
  have b (q:Role):=known_base cp seed A z q
  have a (q:Role) (p:v q≠v (spinRole k .D)) :=
    (b q).inv ((b q).sub (d q) (m.own q)) (by grind)
  have f:=(b _).mul ((b _).sub (b _).one (u _)) (a _ h.ad)
  have g:=(b _).mul (u _) (a _ h.bd)
  exact h.weights.2.2 (m.avoid k _ _ _ f g (a _ h.cd) h.weights.1 h.weights.2.1)

theorem Compass.secret (m:Compass cp seed A S R z v t)
    (u:publicAt cp seed A z (crossRatio v)) (q:Role) :
    ¬publicAt cp seed A z (v q) := by
  have b:=public_closed cp seed A z
  have g:=m.toPerson.meets
  have z:=b.mul u (b.inv (b.sub u b.one) g.away)
  have f:=b.mul z (b.inv (b.sub z b.one) g.rotate.away)
  have w:=b.mul f (b.inv (b.sub f b.one) g.rotate.rotate.away)
  cases q with
  | A=>exact m.miss 1 g.rotate z
  | B=>exact m.miss 2 g.rotate.rotate f
  | C=>exact m.miss 3 g.rotate.rotate.rotate w
  | D=>exact m.miss 0 g u

theorem Compass.transcendent (m:Compass cp seed A S R z v t)
    (u:Dep S (crossRatio v)) (q:Role) :
    ¬Dep S (v q) := fun e=>m.secret (m.globally u) q (m.globally e)
end
end Aperture101.Meridian
