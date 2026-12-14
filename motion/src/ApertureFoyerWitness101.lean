import ApertureFoyerGraph101
/- Uniformly separated actual compatible velocity on every non-Full frozen chart. All bounds are absolute, independent of the chart's finite size. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Foyer
open Ridge.Hull
open Meridian (Role name)
open Ridge.Compression (Mode Fits)
open CapAD101 (Quad)
open Array101.Harp (Scalar Key Space Dark)
open Array101.Chime (Echoes depth hub pins short exchange)
open Array101.OrderCut (Raw)
open Net (rad)
variable {s s₀ F:List V} {t t₀:List (Quad V)}
  {X Y X' Y' Z J:V→K} {W W':Quad V→K×K}
  {p q:V} {e:Quad V} {r₁:Mode V K} {δ R d₀:K}


open Ridge.Compression (reset scale fits_linear)
variable {P:(V→K)→Prop} {g f:V→K} {rr:Nat→V→K} {A:Ultra}
  {ε θ C:K} {r h:Mode V K}
variable {Z' : V→K} {g₀:V⊕V→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def Refuses (s:List V) (t:List (Quad V)) (X Y:V→K) (r:Mode V K):Prop:=
  ∀h Z,Rep t X X Y h Z→¬Size s (reset r h 1) 1

theorem normalize_size (p:0<δ) (a:Box (2*δ) x): Box 2 (δ⁻¹*x):=by
  have e:=bound (show 0≤δ⁻¹ by have:=pos_inv p;grind) a
  have g:=Field.inv_mul_cancel (show δ≠0 by grind)
  rwa [show δ⁻¹*(2*δ)=2 by grind only] at e

theorem normalize_undo (p:0<δ) (a:Box 1 (δ⁻¹*(x-1*y)-1*z)): Box δ (x-1*(y-(-δ)*z)):=by
  have e:=bound (show 0≤δ by grind) a
  have g:=Field.mul_inv_cancel (show δ≠0 by grind)
  rwa [Semiring.mul_one,show δ*(δ⁻¹*(x-1*y)-1*z)=x-1*(y-(-δ)*z) by grind only] at e

theorem witness (cp:Supremum K) (c:Ridge.Hull.Chart s t X Y W) (bad:¬Full t X Y W):
    ∃r:Mode V K,Fits t X W r ∧ Size s r 2 ∧ Refuses s t X Y r:=by
  obtain ⟨r,no⟩:=Classical.not_forall.mp bad
  have p:Fits t X W r:=Classical.byContradiction (fun n=>no (fun q=>(n q).elim))
  have z:¬∃g,Exact t X Y g ∧ ∀i∈double s,g i=pack r i:=by
    rintro ⟨g,h,m⟩
    exact no (fun _=>Exact.matching c.1 h m)
  obtain ⟨δ,q,b,a⟩:=solid cp (Exact.space t X Y) (Exact.zero t X Y) z
  obtain ⟨h,g,hg,sz⟩:=encoded (2*δ) |>.mp a
  have l:=fits_linear t X W
  refine ⟨scale (reset r h 1) δ⁻¹,l.scale_ok (l.reset_ok p (hg.mixed c.2.2) 1) δ⁻¹,
    fun i m=>⟨normalize_size q (sz i m).1,normalize_size q (sz i m).2⟩,?_⟩
  intro h' g' p' w
  apply b
  apply (encoded _).mpr
  refine ⟨_,_,hg.combo p' δ,?_⟩
  intro i j
  exact ⟨normalize_undo q (w i j).1,normalize_undo q (w i j).2⟩

end Foyer
end
end Aperture101.Motion
