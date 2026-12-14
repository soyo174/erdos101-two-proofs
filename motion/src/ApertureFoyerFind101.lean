import ApertureFoyerSwap101
/- A checkpoint family has a column uniformly far from any smaller span. -/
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

variable {η η' γ:K} {M' : V→Fin m→K}
open Net (rad_box)
open Beacon (rename renamed)
open Aperture101.Burst.Meter (Gauge)
variable {ρ:V→I} {s₁:List I} {t₁:List (Quad I)}
  {X₁ Y₁ Y₀:I→K} {W₁ W₀:Quad I→K×K}

open Meridian (tiny tiny_pos tiny_after)
variable {B:K}

open Array101.Wave (Strong link singlemem budget count_sub)
open Array101.Hol (count select_in)
open Array101.Hol.Physical (sides)
open Array101
open CapVal101 (attends)
variable {d₁ b₁:Nat}

variable {zz:Nat→V→K} {aa:Nat→Fin m→K}

variable {NN:Nat→V→Fin k→K} {ZZ:Nat→V→Fin m→K} {dd:Nat→K}
open Burst.Meter (trio facade leadIn leadIn_eta facade_dot Checkpoint ballotBox tailBox)

variable {XX₀ YY₀:Nat→V→K} {WW₀:Nat→Quad V→K×K}

variable {GG:Nat→V→Fin m→K}

theorem find_gap (V:Type) (m:Nat) (p:0<η) :
    ∃δ:K,0<δ ∧ ∀{k:Nat}{s:List V}{M:V→Fin m→K}{N:V→Fin k→K},k<m→
      Checkpoint s M η→∃j:Fin m,∀a:Fin k→K,¬∀i∈s,Box δ (M i j-dot (N i) a):=by
  obtain ⟨θ,tp,te⟩:=scale_down (show (0:K)<2 by grind) p
  have mp:0≤(m:K):=OrderedRing.natCast_nonneg
  obtain ⟨δ,dp,de⟩:=scale_down (show 0<(m:K)+1 by grind) tp
  refine ⟨δ,dp,?_⟩
  intro k s M N l h
  apply Classical.byContradiction
  intro miss
  have all (j:Fin m):∃a:Fin k→K,∀i∈s,Box δ (M i j-dot (N i) a):=by
    apply Classical.byContradiction
    intro e
    exact miss ⟨j,fun a w=>e ⟨a,w⟩⟩
  obtain ⟨L,t⟩:=Classical.axiomOfChoice all
  obtain ⟨a,u,z⟩:=kernel_unit L l
  apply test_large h u (θ:=θ) (by grind)
  intro i y
  let r:=fun j=>dot (N i) (L j)
  have q:dot r a=0:=by
    unfold r
    rw [dot_swap,show (fun i=>dot (fun j=>L j i) a)=fun _=>0 from funext z,(dot_linear _).zero]
  have low:∀j,Box δ ((fun j=>M i j+(-1)*r j) j):=by
    intro j
    have e:=t j i y
    dsimp only [r]
    unfold Box at e ⊢
    grind only
  have small:=Burst.Meter.dot_small u.low low
  rw [dot_linear a (M i) r (-1),turn_dot a r,q,turn_dot a (M i)] at small
  unfold Box at small ⊢
  grind only

end Foyer
end
end Aperture101.Motion
