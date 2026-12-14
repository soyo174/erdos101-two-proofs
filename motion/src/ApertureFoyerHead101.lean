import ApertureFoyerScout101
/- One normalized column augments the inherited checkpoint by an explicit fraction; in particular it gives a genuinely independent (m+1)-tuple. -/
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

theorem Excess.head (u:Excess s M Z) (h:∀i∈s,Box γ (dot (put (Z i) (M i)) a₂))
    (d:0<γ):Box γ (a₂ 0):=by
  rw [←rad_box]
  apply Classical.byContradiction
  intro no
  have ap:0<rad (a₂ 0):=by grind
  have n:a₂ 0≠0:=by
    intro k
    rw [k] at ap
    unfold rad at ap
    grind
  apply u (fun j=> -(a₂ 0)⁻¹*a₂ j.succ)
  intro i v
  have y:=(h i v)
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

theorem Excess.test (u:Excess s M Z) (e:∀i∈s,Box 2 (Z i))
    (t:∀a:Fin m→K,(∀i∈s,Box η (dot (M i) a))→∀j,Box 1 (a j))
    (d:0<γ) (l:γ≤1) (k:3*γ≤η) (a:Fin (m+1)→K)
    (h:∀i∈s,Box γ (dot (put (Z i) (M i)) a)):∀j,Box 1 (a j):=by
  have x:=u.head h d
  apply Fin.cases
  · exact x.widen l
  apply t (fun j=>a j.succ)
  intro i p
  have q:=h i p
  rw [dot_put] at q
  have:=(e _ p).prod x
  unfold Box at *
  grind only

theorem independent (k:0<γ)
    (h:A.p (fun n=>∀a:Fin m→K,(∀i∈ss n,Box γ (dot (MM n i) a))→∀j,Box 1 (a j))):
    Clean A ss MM:=by
  intro a u j
  apply Classical.byContradiction
  intro no
  let c:=2*(a j)⁻¹
  obtain ⟨d,l,w⟩:=scale_down (show 0<rad c+1 by have:=Burst.mag_nonneg c;grind) k
  obtain ⟨n,b,e⟩:=Ultra.exists_at (A.both h (u _ l))
  have q:∀i∈ss n,Box γ (dot (MM n i) (fun j=>c*a j)):=by
    intro i p
    rw [(dot_linear _).scale]
    have v:Box (rad c+1) c:=by rw [←rad_box];grind
    have m:=v.prod (e _ p)
    rw [show (rad c+1)*d=γ by grind] at m
    exact m
  have z:Box 1 (c*a j):=b _ q j
  have:=Field.inv_mul_cancel no
  unfold c Box at z
  grind

end Foyer
end
end Aperture101.Motion
