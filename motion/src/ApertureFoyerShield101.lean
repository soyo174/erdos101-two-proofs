import ApertureFoyerAttach101
/- Soft scalar restriction at an arbitrary positive scale. No supremum normalization or label-specific calibration is required in its application. -/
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

theorem shield (law:Abel.NoCode V K) (cg:Hol.Physical.Cages V K)
    (bar:Hol.Physical.Barrier V K) (cp:Supremum K) (R:K) (d B:Nat) (rp:1≤R)
    (dp:0<d) (bp:0<B) :
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀θ:K,0<θ→
      ∀{s:List V}{t:List (Quad V)}{x y z:V→K}{w S:Quad V→K×K},N≤s.length→
      Raw s t x y w R → Strong s t d → Soft t x z S (θ*δ) →
      (¬∀i∈s,Box θ (z i)) →
      B*count s (fun i=>Box (θ*δ) (z i))<s.length:=by
  obtain ⟨N,n,δ,p,h⟩:=Ripple.force law cg bar cp R d B rp dp bp
  refine ⟨N,n,δ,p,?_⟩
  intro θ tp s t x y z w S g r b a u
  obtain ⟨i,k,q⟩:=Ridge.Slurry.tallest (s:=s) z (by omega)
  have v:θ<rad (z i):=by
    apply Std.not_le.mp
    exact fun e=>u (fun j m=>(rad_box _ _).mp (Std.le_trans (q _ m) e))
  obtain ⟨c,c₀,l⟩:=scale_down (show 0<rad (z i) by grind) (show (0:K)<1 by grind)
  have e:rad c=c:=by unfold rad;grind
  have w₀:0≤c:=by grind
  have dl:rad c*(θ*δ)≤δ:=by
    have y:=OrderedRing.mul_lt_mul_of_pos_left v c₀
    have u:=OrderedRing.mul_lt_mul_of_pos_right y p
    rw [l,Semiring.one_mul] at u
    rw [e,←Semiring.mul_assoc]
    exact Std.le_of_lt u
  have h₁:∀j∈s,Box 1 (c*z j):=by
    intro j m
    rw [←rad_box,Burst.mag_mul,e,←l]
    exact OrderedRing.mul_le_mul_of_nonneg_left (q _ m) w₀
  have h₂:1≤rad (c*z i):=by rw [Burst.mag_mul,e,l];exact Std.le_refl _
  have h₃:=h g r b ((a.smul c).widen dl) h₁ ⟨i,k,h₂⟩
  apply Nat.lt_of_le_of_lt _ h₃
  apply Nat.mul_le_mul_left
  apply Hol.count_mono
  intro j _ n
  exact ((show Box (rad c) c by rw [←rad_box]; exact Std.le_refl _).prod n).widen dl

theorem test_large (u:Checkpoint s M η) (h:UnitVec a₁) (eq:θ+θ=η):
    ¬∀i∈s,Box θ (dot (M i) a₁):=by
  intro q
  obtain ⟨i,p⟩:=h.high
  have b:=u (fun j=>2*a₁ j)
  have r:Box 1 (2*a₁ i):=by
    apply b
    intro v o
    rw [(dot_linear _).scale]
    have y:=q v o
    unfold Box at y ⊢
    grind only
  unfold rad at p
  unfold Box at r
  grind

end Foyer
end
end Aperture101.Motion
