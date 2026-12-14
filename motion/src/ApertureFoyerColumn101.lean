import ApertureFoyerCeiling101
/- Any excess scalar rank has a bounded witness separated by a uniform positive margin from the inherited true columns. No maximal-determinant selection. -/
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

open Array101.Harp (dot dot_linear Linear)
variable {L:(Fin m→K)→V→K} {M:V→Fin m→K}

def Excess (s:List V) (M:V→Fin m→K) (f:V→K):Prop:=
  ∀a:Fin m→K,¬∀i∈s,Box 1 (f i-dot (M i) a)

theorem extra (cp:Supremum K) (a:Seen s t)
    (p:∀j,Scalar t X (fun i=>M i j)) (big:m<depth s t X):
    ∃f:V→K,Scalar t X f ∧ (∀i∈s,Box 2 (f i)) ∧ Excess s M f:=by
  have h:¬∀f,Scalar t X f→Table s M f:=fun h=>by have:=ceiling a h;omega
  obtain ⟨f,v⟩:=Classical.not_forall.mp h
  have l:Scalar t X f:=Classical.byContradiction (fun n=>v (fun q=>(n q).elim))
  have k:¬∃g,Table s M g ∧ ∀i∈s,g i=f i:=by
    rintro ⟨g,⟨c,t⟩,j⟩
    exact v (fun _=>⟨c,fun i q=>(j i q).symm.trans (t i q)⟩)
  obtain ⟨δ,dp,n,g,u,w⟩:=solid cp (Table.space s M) (Table.zero s M) k
  have q:=Array101.Harp.scalar t X
  have eq:Scalar t X (fun i=>f i-g i):=by
    simpa only [Semiring.one_mul] using q.erase l (u.scalar a p) 1
  refine ⟨_,q.mul eq δ⁻¹,fun i b=>normalize_size dp (w i b),?_⟩
  intro b c
  apply n
  have y:Table s M (fun i=>dot (M i) b):=⟨b,fun _ _=>rfl⟩
  refine ⟨_,(Table.space s M).erase u y (-δ),?_⟩
  intro i j
  simpa only [Semiring.one_mul] using normalize_undo (x:=f i) (y:=g i) (z:=dot (M i) b)
    dp (by simpa only [Semiring.one_mul] using c i j)

end Foyer
end
end Aperture101.Motion
