import ApertureFoyerFactor101
/- Transport an actual scalar family through a small diagonal correction, retaining a uniform checkpoint. -/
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

theorem inverse_two (b:2*rad (1-x)≤1):x≠0 ∧ Box 2 x ∧ Box 2 x⁻¹:=by
  have h:0<x ∧ 1≤2*x ∧ x≤2:=by unfold rad at b;split at b <;>grind
  have n:x≠0:=by grind
  refine ⟨n,by unfold Box;grind,?_⟩
  rw [←rad_box]
  apply Classical.byContradiction
  intro no
  have r:=congrArg rad (Field.inv_mul_cancel n)
  rw [Burst.mag_mul,show rad x=x by unfold rad;split <;> grind,
    show rad (1:K)=1 by unfold rad;split <;> grind] at r
  have:=OrderedRing.mul_lt_mul_of_pos_right (show 2<rad x⁻¹ by grind) h.1
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem turn_dot (u v:Fin m→K):dot u v=dot v u:=by
  unfold dot
  apply congrArg (Variation.tot (List.finRange m))
  funext i
  grind

theorem diagonal (a:Seen s t) (u:Ridge.Hull.Cross s t X X' J)
    (l:∀i∈s,2*rad (1-J i)≤1 ∧ Box γ (1-J i))
    (v:∀j,Scalar t X (fun i=>M i j))
    (h:∀i∈s,∀j,Box C (M i j))
    (g:∀w:Fin m→K,(∀i∈s,Box η (dot (M i) w))→∀j,Box 1 (w j))
    (f:η'+η'=η) (e:γ*(2*C)=ε):
    ∃G:V→Fin m→K,(∀j,Scalar t X' (fun i=>G i j)) ∧
      (∀i∈s,∀j,Box (2*C) (G i j)) ∧
      (∀w:Fin m→K,(∀i∈s,Box η' (dot (G i) w))→∀j,Box 1 (w j)) ∧
      (∀i∈s,∀j,Box ε (G i j-M i j)):=by
  let G:=fun i j=>(J i)⁻¹*M i j
  have q:=fun i m=>inverse_two (l i m).1
  have r (i:V) (b:i∈s):M i=fun j=>J i*G i j:=by
    have:=Field.inv_mul_cancel (q i b).1
    funext j
    unfold G
    grind only
  have sz:∀i∈s,∀j,Box (2*C) (G i j):=fun i b j=>(q i b).2.2.prod (h i b j)
  refine ⟨G,?_,sz,?_,?_⟩
  · intro j
    rw [u]
    exact switch a (v j) (fun i b=>congrFun (r i b) j)
  · intro w k
    apply g
    intro i b
    have d:=((q i b).2.1).prod (k _ b)
    rw [r i b,turn_dot,(dot_linear _).scale,turn_dot w,←show 2*η'=η by grind]
    exact d
  intro i b j
  rw [show G i j-M i j=(1-J i)*G i j by have:=congrFun (r i b) j;grind,←e]
  exact (l i b).2.prod (sz _ b j)

end Foyer
end
end Aperture101.Motion
