import ApertureHullCross101
/- Finite all-unrolled openness and exact projective repair of marked charts, including collapsed off-row data. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}


namespace Hull
open Compression (Mode Fits reset scale fits_linear)
open Array101.Harp (Scalar)
variable {p:V} {r h:Mode V K} {X' Y' Z Z':V→K} {W':Quad V→K×K}
  {c₀:K} {e:Quad V} {C₀ D₀:Nat→K}


variable {XX YY ZZ:Nat→V→K} {WW:Nat→Quad V→K×K} {rr:Nat→Mode V K}

variable {θ:K}

/-- The entire motion space is unrolled, all scalar lifts transport both ways,
and both coordinate lifts have a common positive denominator. -/
def Repair (s:List V) (t:List (Quad V)) (X Y X' Y':V→K) (W':Quad V→K×K):Prop:=
  Full t X' Y' W' ∧
  ∃A B Z:V→K, Scalar t X A ∧ Scalar t X B ∧ Scalar t X Z ∧
    Cross s t X X' (fun i=>1-Z i) ∧
    ∀i∈s,2*rad (Z i)≤1 ∧ (1-Z i)*X' i=X i+A i ∧ (1-Z i)*Y' i=Y i+B i

theorem obtain_bases (p:Rep t X X' Y' (move X Y X' Y') Z) (h:∀i∈s,2*rad (Z i)≤1):
    Bases s t X X' (fun i=>1-Z i):=by
  obtain ⟨⟨a,b,f⟩,⟨u,v,g⟩,_⟩:=p
  refine ⟨?_,⟨fun e=> -a e,fun e=>1-b e,?_⟩,⟨fun e=>1+u e,v,?_⟩⟩
  · intro i m;have:=h i m
    unfold rad at this;split at this <;>grind
  · intro e m j
    have:=f _ m j
    grind only
  intro e m j
  have w:=g _ m j
  simp only [move] at w
  unfold times
  grind only

theorem repair (q:Chart s t X Y W) (g:Chart s t X' Y' W')
    (p:Rep t X X' Y' (move X Y X' Y') Z) (h:∀i∈s,2*rad (Z i)≤1)
    (f:∀r,Fits t X W' r→∃z,Rep t X X' Y' r z):
    Repair s t X Y X' Y' W':=by
  have u:=obtain_bases p h
  have a:=cross u q.1 q.2.1 g.2.1
  refine ⟨?_,_,_,Z,p.2.1,p.2.2,p.1,a,?_⟩
  · intro r w
    obtain ⟨z,b⟩:=f _ (u.lower w)
    exact ⟨_,up u a q.1 b⟩
  intro i m
  refine ⟨h i m,?_,?_⟩ <;> simp only [move] <;> grind only

/-- No general position assumption is needed away from marked rows. -/
theorem fix (cp:Supremum K) (q:Chart s t X Y W) (p:Full t X Y W):
    ∃δ:K,0<δ ∧ ∀X' Y' W',Chart s t X' Y' W'→Size s (move X Y X' Y') δ→
      Repair s t X Y X' Y' W':=by
  obtain ⟨θ,l,k⟩:=halve K
  obtain ⟨δ,u,v⟩:=step cp q p l
  refine ⟨δ,u,?_⟩
  intro x y w g b
  have a:=v x y w g b
  obtain ⟨Z,h,d⟩:=solve cp q g.2.2 k l u a (moving q.2.2 g.2.2) u b
  refine repair q g h ?_ ?_
  · intro i m
    have z:=divide u (d i m)
    have:=Field.inv_mul_cancel (by grind:δ≠0)
    rw [show δ⁻¹*(δ*θ)=θ by grind only,←rad_box] at z
    grind only
  intro r f
  obtain ⟨c,o,s₀⟩:=finite_size r s
  obtain ⟨j,v₀,_⟩:=solve cp q g.2.2 k l u a f o s₀
  exact ⟨j,v₀⟩

end Hull
end Ridge
end
end Aperture101.Motion
