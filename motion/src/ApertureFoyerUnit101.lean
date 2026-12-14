import ApertureFoyerFork101
/- Normalize coefficient witnesses at a largest coordinate; works even when the parameter dimension is initially zero. -/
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

structure UnitVec (a:Fin m→K) : Prop where
  low : ∀j,Box 1 (a j)
  high : ∃j,rad (a j)=1

theorem scale_unit (h:∃j,C<rad (a₁ j)) (c:0≤C):
    ∃w:K,0<w ∧ w*C≤1 ∧ UnitVec (fun j=>w*a₁ j):=by
  obtain ⟨j,pos⟩:=h
  have mp:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  obtain ⟨i,_,bound⟩:=Ridge.Slurry.tallest (s:=List.finRange m) a₁ (by simpa using mp)
  have lo:=bound j (List.mem_finRange _)
  obtain ⟨w,wp,eq⟩:=scale_down (show 0<rad (a₁ i) by grind) (show (0:K)<1 by grind)
  have w0:0≤w:=by grind
  have rw₁:rad w=w:=by unfold rad;grind
  refine ⟨w,wp,?_,?_,i,?_⟩
  · exact eq ▸ OrderedRing.mul_le_mul_of_nonneg_left (show C≤rad (a₁ i) by grind) w0
  · intro k
    rw [←rad_box,Burst.mag_mul,rw₁,←eq]
    exact OrderedRing.mul_le_mul_of_nonneg_left (bound k (List.mem_finRange _)) w0
  · rw [Burst.mag_mul,rw₁,eq]

def Check (s:List V) (M:V→Fin m→K) (δ:K) : Prop :=
  ∀a:Fin m→K,(∀i∈s,Box δ (dot (M i) a))→∀j,Box 1 (a j)

theorem unchecked (h:¬Check s M δ):
    ∃a:Fin m→K,UnitVec a ∧ ∀i∈s,Box δ (dot (M i) a):=by
  obtain ⟨a,g⟩:=Classical.not_forall.mp h
  have f:∀i∈s,Box δ (dot (M i) a):=by
    apply Classical.byContradiction
    intro q
    exact g (fun k=>False.elim (q k))
  obtain ⟨j,b⟩:=Classical.not_forall.mp (show ¬∀j,Box 1 (a j) from fun k=>g (fun _=>k))
  rw [←rad_box] at b
  obtain ⟨w,wp,l,u⟩:=scale_unit (C:=1) ⟨j,Std.not_le.mp b⟩ (by grind)
  refine ⟨_,u,fun i t=>?_⟩
  rw [(dot_linear _).scale]
  have z:= (show Box 1 w by unfold Box;grind).prod (f i t)
  rw [show (1:K)*δ=δ by grind] at z
  exact z

end Foyer
end
end Aperture101.Motion
