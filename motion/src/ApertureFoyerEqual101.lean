import ApertureFoyerPillars101
/- A single inverse test gives the matching exact lower bound on the varying frozen charts. Combine with the soft-space upper bound. -/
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

variable {ss:Nat→List V} {tt:Nat→List (Quad V)} {XX YY:Nat→V→K}
  {WW:Nat→Quad V→K×K} {MM:Nat→V→Fin m→K} {rr₁:Nat→Mode V K}

open Array101.Ripple (Soft Near)
variable {XX' YY':Nat→V→K} {WW':Nat→Quad V→K×K}
  {U₁ U₂ V₁ V₂ Z₁ Z₂:V→K} {A₀ B₀ C₀ D₀:K} {w₁:Quad V→K×K}

variable {a₁:Fin m→K} {a₂:Fin (m+1)→K}

variable {η:K}

theorem test_indep (hp:0<η)
    (j:∀a:Fin m→K,(∀i∈s,Box η (dot (M i) a))→∀k,Box 1 (a k))
    (a:Fin m→K) (v:∀i∈s,dot (M i) a=0):∀k,a k=0:=by
  intro k
  apply Classical.byContradiction
  intro no
  let c:K:=2*(a k)⁻¹
  have w:∀i∈s,Box η (dot (M i) (fun l=>c*a l)):=by
    intro i p
    rw [(dot_linear _).scale,v i p]
    unfold Box
    grind
  have z:Box 1 (c*a k):=j _ w k
  have:=Field.inv_mul_cancel no
  unfold c Box at z
  grind

theorem test_lower (hp:0<η) (sc:∀j,Scalar t X (fun i=>M i j))
    (j:∀a:Fin m→K,(∀i∈s,Box η (dot (M i) a))→∀k,Box 1 (a k)):
    m≤depth s t X:=
  Enough.family (Array101.Harp.scalar t X) ⟨fun _=>0,fun _=>0,fun _ _ _=>by grind⟩ sc
    (test_indep hp j) (hub s t X) (pins s t X)

theorem Pillars.high (p:Pillars A ss tt XX MM C η):
    A.p (fun n=>m≤depth (ss n) (tt n) (XX n)):=
  A.more (A.both p.exacts p.test) (fun _ k=>test_lower p.positive k.1 k.2)

theorem rigid_eq (cp:Supremum K) (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (p:Pillars A ss tt XX MM C η) (b:¬Thick A ss tt XX' (m+1))
    (u:Unwinds A ss tt XX' YY' WW'):
    A.p (fun n=>Full (tt n) (XX n) (YY n) (WW n) ∧ depth (ss n) (tt n) (XX n)=m):=
  A.more (A.both (rigid cp q p b u) p.high)
    (fun _ i=>⟨i.1.1,Nat.le_antisymm i.1.2 i.2⟩)

end Foyer
end
end Aperture101.Motion
