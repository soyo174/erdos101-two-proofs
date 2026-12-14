import AperturePrimitive101
import PalmPlane101
/- Zero mixed logarithmic curvature yields multiplicative separation by the mean value theorem. -/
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

def shadowX (U:K→K→K) (b:K) := fun x=>U x b
def shadowY (U:K→K→K) (a b:K) := fun y=>U a b*(U a y)⁻¹

theorem zero_rate (p:Grad A f x y) (q:Grad A g x z)
    (e:f x≠0) (d:g x≠0) (h:y*(f x)⁻¹=z*(g x)⁻¹) :
    Grad A (fun t=>f t*(g t)⁻¹) x 0 := by
  have m:=p.prod (q.inv d)
  have a:=congrArg (fun s=>s*(f x)) h
  have b:=Field.inv_mul_cancel e
  have eq:y=f x*(z*(g x)⁻¹) := by grind
  have w:y*(g x)⁻¹+f x*((0-z)*(g x)⁻¹*(g x)⁻¹)=0 := by grind
  rw [w] at m
  exact m

def XSound (A:Ultra) (f:K→K) (a b:K) :=
  SmoothOn A f a b ∧ ∀x,Interior a b x→f x≠0

variable (pl:Plane A P x₁ x₂ y₁ y₂ z₁ z₂ U Ux Y)
  (cp:Supremum K) (oa:Interior x₁ x₂ a) (ob:Interior y₁ y₂ b)
include pl

theorem left_signal (ob:Interior y₁ y₂ b) :
    XSound A (shadowX U b) x₁ x₂ :=
  ⟨fun x i=>(pl.turn x b i ob).2.1.regular,fun x i=>(pl.turn x b i ob).1⟩

theorem right_signal (oa:Interior x₁ x₂ a) (ob:Interior y₁ y₂ b) :
    XSound A (shadowY U a b) y₁ y₂ := by
  constructor
  · intro y j
    have p:=pl.turn a y oa j
    exact (Grad.constants A y (U a b)).regular.prod (p.2.2.2.inv p.1)
  intro y j
  have m:=Field.inv_mul_cancel (pl.turn a y oa j).1
  have n:=(pl.turn a b oa ob).1
  unfold shadowY
  grind

include cp oa ob
theorem flat_ratio (hx:Interior x₁ x₂ x) (hy:Interior y₁ y₂ y) :
    shadowX U b x = shadowY U a b y*U x y := by
  have fixed (s:K) (hs:Interior x₁ x₂ s) :
      Grad A (fun t=>U t b*(U t y)⁻¹) s 0 := by
    have f:=pl.turn s b hs ob
    have g:=pl.turn s y hs hy
    exact zero_rate f.2.1 g.2.1 f.1 g.1
      (level cp (f:=fun t=>Ux s t*(U s t)⁻¹) (A:=A)
        (fun t ht=>(pl.turn s t hs ht).2.2.1) ob hy)
  have m:=level cp fixed hx oa
  have z:=Field.inv_mul_cancel (pl.turn x y hx hy).1
  unfold shadowX shadowY
  grind

def liftX (U:K→K→K) (a b:K) := primitive (shadowX U b) a
def liftY (U:K→K→K) (a b:K) := primitive (shadowY U a b) b
def liftZ (U Y:K→K→K) (a b:K) := fun z=>liftX U a b a+liftY U a b (Y a z)

theorem plus_row (hx:Interior x₁ x₂ x) (hz:Interior z₁ z₂ z) :
    liftX U a b x + liftY U a b (Y x z) = liftZ U Y a b z := by
  apply level cp (A:=A) (f:=fun s=>liftX U a b s+liftY U a b (Y s z)) _ hx oa
  intro s hs
  have h:=pl.level s z hs hz
  have dx:=(left_signal pl ob).1.grad cp oa hs
  have dy:=(right_signal pl oa ob).1.grad cp ob h.1
  have e:=dx.add (dy.comp (f:=fun t=>Y t z) (x:=s) h.2.2)
  have n:=flat_ratio pl cp oa ob hs h.1
  rw [show shadowX U b s+shadowY U a b (Y s z)*(0-U s (Y s z))=0 by grind] at e
  exact e

theorem liftX_one (i:Interior x₁ x₂ x) (j:Interior x₁ x₂ y)
    (e:liftX U a b x=liftX U a b y) : x=y :=
  (left_signal pl ob).1.distinct cp oa (left_signal pl ob).2 i j e

theorem liftY_one (i:Interior y₁ y₂ x) (j:Interior y₁ y₂ y)
    (e:liftY U a b x=liftY U a b y) : x=y :=
  (right_signal pl oa ob).1.distinct cp ob (right_signal pl oa ob).2 i j e

theorem liftZ_one (i:Interior z₁ z₂ x) (j:Interior z₁ z₂ y)
    (e:liftZ U Y a b x=liftZ U Y a b y) : x=y := by
  apply pl.single a x y oa i j
  apply liftY_one pl cp oa ob (pl.level a x oa i).1 (pl.level a y oa j).1
  unfold liftZ at e
  grind
end
end Aperture101.Sundial
