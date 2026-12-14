import AperturePress101
/- Separate the affine and radial parts of an augmented projective field and fix a common allowance. -/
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

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

open Array101.Reed (plus diff linked)
variable {C B₀ E₀ A₀:K} {L₁ L₂ L₃:List K} {z₁ z₂ z₃:V→K}
  {Z:V→Fin (q₀+1+1+1)→K} {σ τ:Quad V→Fin (q₀+1+1+1)→K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem draw_eq (A:List (Rail K)) (l:List K) (o:Bool) (x:K):
    Atrium.draw A l o x=mix (A.map fun u=>rail u o) l+x*mix (A.map fun u=>u.2.2) l:=by
  induction A generalizing l with
  | nil=>simp only [List.map_nil,mix,Atrium.draw];grind
  | cons p A ih=>
    cases l with
    | nil=>simp only [List.map_cons,mix,Atrium.draw];grind
    | cons z w=>
      rw [Atrium.draw,ih]
      simp only [List.map_cons,mix,plumb]
      grind

def along (X Y:V→K) (Z:V→List K) (M:Motor K) (A:List (Rail K)) (z:K):V→K:=
  curve X Y Z M.p (M.a+z) M.b (A.map fun u=>u.1)

def charge (X Y:V→K) (Z:V→List K) (M:Motor K) (A:List (Rail K)) (z:K):V→K:=
  curve X Y Z (0-z) M.i M.j (A.map fun u=>u.2.2)

def outflow (X Y:V→K) (Z:V→List K) (M:Motor K) (A:List (Rail K)) (z:K):V→K:=
  curve X Y Z M.q M.c (M.d+z) ((0-1)::(A.map fun u=>u.2.1))

theorem priced (X Y:V→K) (Z:V→Fin (q₀+1+1+1)→K) (M:Motor K) (A:List (Rail K))
    (δ z:K) (p:V)
    (l:low (trimX X Y (fun _=>0) (fun p=>tones (rest Z p)) M A)
      (trimY X Y (first Z) (fun p=>tones (rest Z p)) M A) δ p):
    let w:=fun p=>tones (rest Z p)
    let B:=charge X Y w M A z p
    rad (along X Y w M A z p+X p*B)≤δ ∧
    rad (outflow X Y (fun p=>tones (Z p)) M A z p+Y p*B)≤δ:=by
  unfold low trimX trimY Motor.X Motor.Y Array101.Pearl.xfield Array101.Pearl.yfield at l
  rw [draw_eq,draw_eq] at l
  simp only [rail,Bool.false_eq_true,if_false,if_true] at l
  dsimp
  unfold along outflow charge curve
  simp only [tones_head,mix,rad_box]
  unfold Box at *
  grind

def lever (C R:K):K:= C+R*C*C*(2+8*R*(2+R))

theorem allowance (c:1≤C) (r:1≤R):
    ∃δ:K,0<δ ∧ ∀M:K, 0≤M→
      let E:=δ+R*M
      1≤C*E→M≤C*shrink R (C*E*δ) δ→False:=by
  have p:0<C:=by grind
  have u:0<R:=by grind
  have v:=OrderedRing.mul_pos u p
  have w:=OrderedRing.mul_pos v p
  have y:=OrderedRing.mul_pos (show 0<8*R by grind) (show 0<2+R by grind)
  have z:=OrderedRing.mul_pos w (show 0<2+8*R*(2+R) by grind)
  have b:0<lever C R:=by unfold lever;grind
  obtain ⟨δ,g,t⟩:=scale_down (show 0<2*lever C R by grind) (show (0:K)<1 by grind)
  refine ⟨δ,g,?_⟩
  intro M j E d q
  have e:0<E:=by have:=OrderedRing.mul_nonneg (Std.le_of_lt u) j;unfold E;grind
  have a:δ≤C*E*δ:=by have:=OrderedRing.mul_le_mul_of_nonneg_right d (Std.le_of_lt g);grind
  have h:shrink R (C*E*δ) δ≤(2+8*R*(2+R))*(C*E*δ):=by
    have:=OrderedRing.mul_le_mul_of_nonneg_left a (show 0≤8*R by grind)
    unfold shrink
    grind
  have k:=OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt p)
  have o:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans q k) (Std.le_of_lt u)
  have f:E≤lever C R*E*δ:=by
    have : E=δ+R*M:=rfl
    unfold lever
    grind
  have eq:2*(lever C R*E*δ)=E:=by
    rw [show 2*(lever C R*E*δ)=δ*(2*lever C R)*E by grind,t]
    grind
  grind

end Slurry
end Ridge
end
end Aperture101.Motion
