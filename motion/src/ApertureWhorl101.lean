import ApertureGlade101
/- Full scalar frame and a single obstructed motion in the original chart: coordinate correction and exact incidence count. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

namespace Ridge
open Array101.Sail Meridian
open CapAD101 (Quad)
open Glint
open CapVal101 CapViewAD101
open Array101.OrderCut hiding pick
open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Reed (Height Distant compatible)
open Array101.Wave (Strong Lift)
open Array101.Harp (Frame Linear toll rent dot unit)
open Net (rad rad_box)
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {t l₁:List (Quad V)} {X Y:V→K} {W:Quad V→K×K} {e₁:Quad V}
  {R L δ ε η:K} {N D B J:Nat} {F G:ChartCoef K}
  {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K}
  {p₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K}
  {ι κ:Type}

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

open Array101.Reed (combine combine_apply upper sealedLinear steadied gain drop renew)
open Array101.Abel (box mem_box)

namespace Weft
variable {A₀:Plan K} {w₁:Index q₀→K}



def Axis (V:Type) (R:K) (J D k m q N:Nat):Prop:=
    ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K} {a b c:K},
      N≤s.length→Strong s t J→Raw s t X (shear X Y a b c) (recenter W a b c) R→
      Height s t X (shear X Y a b c) (recenter W a b c)→c≠0→
      Facet s t X (recenter W a b c) Z σ τ J (Array101.Reed.room R 1)→compatible t X U V₀ W W₀→
      ¬Motion.unrolled t X Y U V₀→∀F:ChartCoef K,(∃i∈ilist m (7+2*q),F i≠0)→
      D*count t (fun e=>script m F (long7 k X W W₀ σ τ e)=0)<s.length^2

theorem near_exact (c:compatible t X U₀ V₀ W W₀) (h:0<δ): Near t X U₀ V₀ W W₀ δ:=by
  intro e v i
  have a:=c e v i
  unfold Box
  grind

theorem exact_axis (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (rp:1≤R) (jp:0<J) (dp:0<D) (k m q:Nat):
    ∃N:Nat,0<N ∧ Axis V R J D k m q N:=by
  obtain ⟨ε,ep,N,np,b⟩:=lift_plan law cg bar cp R J rp jp
  have rp':1≤Array101.Reed.room R 1:=by unfold Array101.Reed.room;grind
  obtain ⟨L,lp,δ,δp,f⟩:=spray law cg bar cp rp' jp dp ep (4*J) k (grade q m) q
  refine ⟨N+L,by omega,?_⟩
  intro s t X Y U V₀ W W₀ Z σ τ a b₁ c w g raw hgt z facet c₀ no F active
  have pg:Pages t X (fun p=>tones (Z p)) (fun e=>outlines (σ e) (τ e)):=
    fun _ v i=>facet.line v i
  have c₁:=compatible_change a b₁ c c₀
  have bad:¬Ambient s X (shear X Y a b₁ c) U (Ridge.tip U V₀ a c) (fun p=>tones (Z p)):=
    fun h=>no (unshear z (to_unrolled raw pg h))
  obtain ⟨M,α,u,small,dist⟩:=b (by omega : N≤s.length) raw g hgt pg c₁ bad
  have shift:=cut_exact raw pg c₁ M α
  have arm:=Array101.Reed.arm raw hgt shift rp (show (1:K)≤1 by grind) (fun i j=>small i j)
  obtain ⟨G,ac,eq⟩:=changed M a b₁ z u active
  obtain ⟨μ,p⟩:=polish ac
  have d:=f (by omega : L≤s.length) arm.raw g arm.ori (near_exact shift δp) small arm.cap arm.vel facet dist _ p
  apply Nat.lt_of_le_of_lt _ d
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e v eq₀
  have h:=eq (pack k X W W₀ σ τ e)
  rw [send_book,pack_book] at h
  rw [script_scale]
  change Box δ (μ*script _ G (long7 k X (recenter W a b₁ c)
    (widenW (recenter W a b₁ c) (magnify W₀ c) (fun e=>outlines (σ e) (τ e)) M α) σ τ e))
  rw [h,eq₀]
  unfold Box
  grind
end Weft
end Ridge
end
end Aperture101.Motion
