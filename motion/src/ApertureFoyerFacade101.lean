import ApertureFoyerPlane101
/- A fixed-rank asymptotic basis may always start with the physical triple, and its checkpoint is uniform on an ultralarge set. Maximal rank is unnecessary. -/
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

theorem base_at (cp:Supremum K)
    (u:A.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (dd n) (YY n) (WW n)))
    (h:Thick A ss tt XX k) (b:m+3≤k):
    ∃Z:Nat→V→Fin m→K,(∀j,Faint A ss tt XX (fun n i=>Z n i j)) ∧
      Clean A ss (fun n=>facade (XX n) (YY n) (Z n)) ∧
      ∃η:K,0<η ∧ A.p (fun n=>Checkpoint (ss n) (facade (XX n) (YY n) (Z n)) η):=by
  obtain ⟨Z,p,q⟩:=expand_facade (clean_plane cp u) h b
  exact ⟨Z,p,q,q.checkpoint cp (faint_facade u p)⟩

theorem rebase (cp:Supremum K)
    (u:A.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (dd n) (YY n) (WW n)))
    (h:Thick A ss tt XX k) (b:3≤k):
    ∃m:Nat,m+3=k ∧ ∃Z:Nat→V→Fin m→K,(∀j,Faint A ss tt XX (fun n i=>Z n i j)) ∧
      Clean A ss (fun n=>facade (XX n) (YY n) (Z n)) ∧
      ∃η:K,0<η ∧ A.p (fun n=>Checkpoint (ss n) (facade (XX n) (YY n) (Z n)) η):=by
  exact ⟨k-3,by omega,base_at cp u h (by omega)⟩

theorem optimal (cp:Supremum K)
    (u:A.p (fun n=>Gauge (ss n) (tt n) (XX n) (YY₀ n) (WW₀ n) R (dd n) (YY n) (WW n)))
    (h:Thick A ss tt XX k) (b:¬Thick A ss tt XX (k+1)):
    ∃m:Nat,m+3=k ∧ ∃Z:Nat→V→Fin m→K,(∀j,Faint A ss tt XX (fun n i=>Z n i j)) ∧
      Clean A ss (fun n=>facade (XX n) (YY n) (Z n)) ∧
      Frame A ss tt XX (fun n=>facade (XX n) (YY n) (Z n)) ∧
      ∃η:K,0<η ∧ A.p (fun n=>Checkpoint (ss n) (facade (XX n) (YY n) (Z n)) η):=by
  obtain ⟨M,c,f⟩:=h
  have k3:3≤k:=(lower c f b).bounds (at_least_three cp u)
  obtain ⟨m,rfl,Z,p,q,t⟩:=rebase cp u ⟨M,c,f⟩ k3
  exact ⟨m,rfl,Z,p,q,lower q (faint_facade u p) b,t⟩

end Foyer
end
end Aperture101.Motion
