import ReedTask101
namespace Array101.Reed
open Lean.Grind Classical
open Aperture101 Aperture101.Germ Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Glint
open Array101.OrderCut (Raw)
open Aperture101.Meridian (Role name)
open CapAD101 (Quad)
open Array101.Hol (count)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K V E I J : Type} [Field K] {m n d t k h r j q b : Nat}
  {xs ys zs : List (E→K)} {f g u v w z:E→K} {a c:K}


open Array101.Abel (box mem_box box_length selected charge cleanBox)
open Hol (total select select_in)
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
open Aperture101.Sundial
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s z₀:List V} {T L:List (Quad V)} {x y:V→K} {w S:Quad V→K×K}
  {R δ ε H c₀ h₀ u₀ v₀ z₁:K} {e g':Quad V} {i o:Role} {D B M N:Nat}

structure Height (s:List V) (T:List (Quad V)) (_x y:V→K) (w:Quad V→K×K):Prop where
  small : ∀p∈s,Box 1 (y p)
  rise : ∃e∈T, w e=(0,0)
  tall : ∃p∈s,y p=1 ∨ y p= -1

def Distant (s:List V) (x y U V₀:V→K) (H:Nat) (ε:K):Prop:=
  ∀M:Motor K,s.length≤H*count s (fun p=>¬(Box ε (U p-M.X (x p) (y p)) ∧
    Box ε (V₀ p-M.Y (x p) (y p))))

def Normalize (V:Type) (R:K) (d:Nat):Prop:=
  ∃B:Nat,∃ε:K,0<ε ∧ ∃N:Nat,0<N ∧
    ∀{s:List V} {T:List (Quad V)} {x y:V→K} {w:Quad V→K×K}
      {U V₀:V→K} {S:Quad V→K×K},
      N≤s.length→Raw s T x y w R→Wave.Strong s T d→Height s T x y w→
      compatible T x U V₀ w S→¬Mast.display s x y U V₀→
      ∃M:Motor K,∃α:K,α≠0 ∧
      let U' := fun p=>α*(U p-M.X (x p) (y p))
      let V' := fun p=>α*(V₀ p-M.Y (x p) (y p))
      (∀p∈s,Box 1 (U' p) ∧ Box 1 (V' p)) ∧ Distant s x y U' V' B ε

end
end Array101.Reed
#print axioms Array101.Reed.Normalize