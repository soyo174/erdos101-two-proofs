import ApertureFoyerResidual101
/- Shadow the varying frozen patterns by nearby genuine drawings. Neither the supports nor the row sets are required to stabilize. -/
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

structure Shadow (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX YY XX' YY':Nat→V→K) (WW WW':Nat→Quad V→K×K) (R:K):Prop where
  pos:0≤R
  chart:A.p (fun n=>Ridge.Hull.Chart (ss n) (tt n) (XX n) (YY n) (WW n))
  size:A.p (fun n=>∀i∈ss n,Box R (XX n i) ∧ Box R (YY n i))
  slope:A.p (fun n=>∀e∈tt n,Box 1 (WW n e).1)
  toll:∀δ:K,0<δ→A.p (fun n=>Offset (ss n) (tt n) (XX n) (YY n) (XX' n) (YY' n) (WW n) (WW' n) δ)

def Faint (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX zz:Nat→V→K):Prop:=
  (∃d:K,0≤d ∧ A.p (fun n=>∀i∈ss n,Box d (zz n i))) ∧
  ∀ε:K,0<ε→A.p (fun n=>∃S,Soft (tt n) (XX n) (zz n) S ε)

def Flicker (A:Ultra) (ss:Nat→List V) (tt:Nat→List (Quad V))
    (XX:Nat→V→K) (WW:Nat→Quad V→K×K) (rr:Nat→Mode V K):Prop:=
  (∃d:K,0≤d ∧ A.p (fun n=>Size (ss n) (rr n) d)) ∧
  ∀ε:K,0<ε→A.p (fun n=>∃S,Near (tt n) (XX n) (rr n).u (rr n).v (WW n) S ε)

theorem Shadow.column (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (b:A.p (fun n=>Scalar (tt n) (XX n) (rr n) ∧ ∀i∈ss n,Box 2 (rr n i))):
    Faint A ss tt XX' rr:=by
  refine ⟨⟨2,by grind,A.more b (fun _ h=>h.2)⟩,?_⟩
  intro ε ep
  obtain ⟨δ,dp,k⟩:=scale_down (show (0:K)<4 by grind) ep
  rw [←k]
  apply A.more (A.both q.chart (A.both b (q.toll _ dp)))
  rintro n ⟨h,⟨w,j⟩,p⟩
  exact scalar_soft h w j p

theorem Shadow.velocity (q:Shadow A ss tt XX YY XX' YY' WW WW' R)
    (b:A.p (fun n=>Fits (tt n) (XX n) (WW n) (rr₁ n) ∧ Size (ss n) (rr₁ n) 2)):
    Flicker A ss tt XX' WW' rr₁:=by
  refine ⟨⟨2,by grind,A.more b (fun _ h=>h.2)⟩,?_⟩
  intro ε ep
  obtain ⟨δ,dp,k⟩:=scale_down (show (0:K)<10 by grind) ep
  rw [←k]
  apply A.more (A.both (A.both q.chart q.slope) (A.both b (q.toll _ dp)))
  rintro n ⟨⟨h,v⟩,⟨w,j⟩,p⟩
  exact motion_near h v w j p

end Foyer
end
end Aperture101.Motion
