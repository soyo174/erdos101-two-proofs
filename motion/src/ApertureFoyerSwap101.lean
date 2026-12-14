import ApertureFoyerShield101
/- A rectangular projection with fewer rows has a kernel vector of norm one. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_swap (M:Fin m→Fin k→K) (z:Fin m→K) (v:Fin k→K) :
    dot (fun j=>dot v (M j)) z=dot v (fun i=>dot (fun j=>M j i) z):=by
  induction m with
  | zero =>
    have h (x y:Fin 0→K):dot x y=0:=by simp [dot,Variation.tot]
    simp only [h,(dot_linear _).zero]
  | succ m ih =>
    rw [dot_front (fun j=>dot v (M j)),ih (fun j=>M j.succ) (fun j=>z j.succ)]
    have e:(fun i=>dot (fun j=>M j i) z)=
        fun i=>dot (fun j:Fin m=>M j.succ i) (fun j=>z j.succ)+z 0*M 0 i:=by
      funext i
      rw [dot_front (fun j=>M j i)]
      grind only
    rw [e,dot_linear v (fun i=>dot (fun j:Fin m=>M j.succ i) (fun j=>z j.succ)) (M 0) (z 0)]
    grind only

theorem kernel_unit (M:Fin m→Fin k→K) (l:k<m):
    ∃a:Fin m→K,UnitVec a ∧ ∀i,dot (fun j=>M j i) a=0:=by
  have bad:¬∀a:Fin m→K,(∀i,dot (fun j=>M j i) a=0)→∀j,a j=0:=by
    intro h
    have q:Space (fun _ :Fin k→K=>True):=⟨fun _ _=>trivial,fun _ _ _=>trivial⟩
    have z:Enough (List.finRange k) (fun _ :Fin k→K=>True) m:=by
      apply Enough.family (M:=fun i j=>M j i) q trivial (fun _=>trivial)
      intro a p
      exact h a (fun i=>p i (List.mem_finRange _))
    have y:=z (List.finRange k) (fun _ _ w=>w)
    rw [List.length_finRange] at y
    omega
  obtain ⟨a,g⟩:=Classical.not_forall.mp bad
  have v:∀i,dot (fun j=>M j i) a=0:=Classical.byContradiction (fun e=>g (fun y=>(e y).elim))
  obtain ⟨j,no⟩:=Classical.not_forall.mp (show ¬∀j,a j=0 from fun u=>g (fun _=>u))
  obtain ⟨w,_,_,u⟩:=scale_unit (a₁:=a) (C:=0) ⟨j,by unfold rad;grind⟩ (by grind)
  refine ⟨_,u,fun i=>?_⟩
  rw [(dot_linear _).scale,v]
  grind

end Foyer
end
end Aperture101.Motion
