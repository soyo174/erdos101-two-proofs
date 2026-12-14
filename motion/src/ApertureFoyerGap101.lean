import ApertureFoyerFacade101
/- Explicit single-column conditioning criterion on finite tables. The lower margin is fixed before the table or the forms are given. -/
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

theorem gap_head (u:∀a:Fin m→K,¬∀i∈s,Box δ (Z i-dot (M i) a))
    (h:∀i∈s,Box γ (dot (put (Z i) (M i)) a₂)) (g:γ≤θ*δ)
    (d:0<δ) (j:0<θ) : Box θ (a₂ 0):=by
  rw [←rad_box]
  apply Classical.byContradiction
  intro no
  have ap:0<rad (a₂ 0):=by grind
  have n:a₂ 0≠0:=by
    intro k
    rw [k] at ap
    unfold rad at ap
    grind
  have l:=OrderedRing.mul_lt_mul_of_pos_right (Std.not_le.mp no) d
  apply u (fun j=> -(a₂ 0)⁻¹*a₂ j.succ)
  intro i v
  have y:=h i v
  rw [dot_put,←rad_box] at y
  rw [←rad_box]
  apply Classical.byContradiction
  intro big
  have w:=OrderedRing.mul_lt_mul_of_pos_left (Std.not_le.mp big) ap
  rw [←Burst.mag_mul,(dot_linear _).scale] at w
  have:=Field.mul_inv_cancel n
  rw [show a₂ 0*(Z i- -(a₂ 0)⁻¹*dot (M i) (fun j=>a₂ j.succ))=
      Z i*a₂ 0+dot (M i) (fun j=>a₂ j.succ) by grind only] at w
  grind

theorem gap_check (d:0<δ) (p:0<η) (c:0≤C):
    ∃γ:K,0<γ ∧ ∀{s:List V} {M:V→Fin m→K} {Z:V→K},
      Checkpoint s M η → (∀i∈s,Box C (Z i)) →
      (∀a:Fin m→K,¬∀i∈s,Box δ (Z i-dot (M i) a)) →
      Checkpoint s (fun i=>put (Z i) (M i)) γ:=by
  obtain ⟨ε,ep,l,k⟩:=small_fee p
  obtain ⟨θ,tp,b⟩:=scale_down (show 0<C+1 by grind) ep
  have h₁:=OrderedRing.mul_nonneg (show 0≤θ by grind) c
  have h₂:=OrderedRing.mul_pos tp d
  have y:∃γ:K,0<γ ∧ γ≤θ*δ ∧ γ≤ε:=by
    by_cases q:θ*δ≤ε
    · exact ⟨θ*δ,h₂,by grind,q⟩
    · exact ⟨ε,ep,by grind,by grind⟩
  obtain ⟨γ,gp,g,h⟩:=y
  refine ⟨γ,gp,?_⟩
  intro s M Z r z u a v
  have ap:=gap_head u v g d tp
  apply Fin.cases
  · exact ap.widen (by grind only)
  apply r (fun j=>a j.succ)
  intro i mi
  have y:=v i mi
  rw [dot_put] at y
  have q:=(z i mi).prod ap
  unfold Box at q y ⊢
  grind only

end Foyer
end
end Aperture101.Motion
