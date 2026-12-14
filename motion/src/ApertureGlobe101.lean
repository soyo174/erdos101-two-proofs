import AperturePerch101
/- Sparse polynomial shadows of nonprojective motions with a homogeneous first-order lift. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem blanket_phase (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (bp:0<B) (k m:Nat):
    ∃N:Nat,0<N ∧ ∀{σ:List V} {E:List (Quad V)} {X Y U₁ U₂:V→K}
      {W:Quad V→K×K} {ζ η:Quad V→K} {f:ChartCoef K},
      N≤σ.length→Raw σ E X Y W R→Strong σ E J→
      phase E X U₁ U₂ W ζ η→unrolled E X Y U₁ U₂→Active m 7 f→
      σ.length^2≤B*count E (inspect k m f X W ζ η)→display σ X Y U₁ U₂:=by
  obtain ⟨N,_,p⟩:=blanket law cg bar cp rp jp bp k (7*(m*2))
  refine ⟨N+B+2,by omega,?_⟩
  intro σ E X Y U₁ U₂ W ζ η f n r j g u h d
  obtain ⟨Z,C,T,a⟩:=fill r g u
  have large:2≤E.length:=by
    by_cases z:2≤E.length
    · exact z
    have c:count E (inspect k m f X W ζ η)≤E.length:=List.length_filter_le _ _
    have v:B*count E (inspect k m f X W ζ η)≤B*1:=Nat.mul_le_mul_left _ (by omega)
    have y:σ.length≤σ.length^2:=Nat.le_self_pow (by decide) _
    omega
  obtain ⟨e,he,l,hl,ne⟩:=Parallel.distinct j r large
  obtain ⟨u,v⟩:=envelope r a.lines e he
  have b:C e 0≠C l 0:=by rw [a.row,a.row];exact ne
  obtain ⟨ℓ,v₀,w⟩:=unit_axis u (envelope r a.lines l hl).1 b
  have d':σ.length^2≤B*count E (fun e=>stain m f (audit k X C T e)=0):=
    Nat.le_trans d (Nat.mul_le_mul_left _ (count_mono E (fun _ x=>a.read x)))
  exact a.project (narrow u v v₀ a.y w h
    (p (by omega) r j a.lines (tint_stain m f) d'))

end Mast

end
end Aperture101.Motion
