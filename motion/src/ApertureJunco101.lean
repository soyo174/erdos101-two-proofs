import ApertureVellum101
/- Select a single obstruction per anchor; vertical poles take priority and change no angle. -/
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

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

variable {P:Mode V K→Prop} {r h:Mode V K}

def ChoiceAt (P:Mode V K→Prop) (s:List V) (p:V) (x:Mode V K×K):=
  P x.1 ∧ x.1.v p≠0 ∧ 0<x.2 ∧ Small s x.1 x.2

theorem rad_gt (h:x≠0):0<rad x:=by
  unfold rad
  split <;> grind

theorem bound_normal (cp:Supremum K) (b:LinearFamily P) (p:V)
    (q:∀r,P r→Quiet s r→r.v p=0)
    (w:∃h,P h ∧ h.v p≠0):
    ∃h,P h ∧ h.v p=1 ∧ ∀r,P r→∀a:K,0≤a→Small s r a→
      ∀i∈s,rad (r.v p*h.u i)≤2*a:=by
  obtain ⟨j,z,ne⟩:=w
  obtain ⟨B,hb,k⟩:=budget s j
  obtain ⟨C,_,f⟩:=stabilize b s p q
  obtain ⟨⟨v,y⟩,⟨m,t,d,D⟩,best⟩:=Variation.half (A:=ChoiceAt P s p) cp
    (fun x=>rad (x.1.v p)) Prod.snd ⟨(j,B),z,ne,hb,k⟩
    (fun _ x=>⟨rad_gt x.2.1,x.2.2.1⟩) C
    (fun x a=>f x.1 a.1 x.2 (Std.le_of_lt a.2.2.1) a.2.2.2)
  let w:=scale v (v.v p)⁻¹
  refine ⟨w,b.scale_ok m _,Field.inv_mul_cancel t,?_⟩
  intro r r₁ a a₁ r₂ i hi
  by_cases e:r.v p=0
  · rw [e]
    unfold rad
    grind
  have l:0<a:=by
    have ne:=rad_gt e
    have n:=f r r₁ a a₁ r₂
    by_cases h:a=0
    · rw [h] at n
      grind
    grind
  have y₁:rad (r.v p)*y<2*rad (v.v p)*a:=best (r,a) ⟨r₁,e,l,r₂⟩
  have y₂:=product (Std.le_refl (rad (r.v p))) (D i hi)
  apply Variation.drop_right (rad_gt t)
  rw [←mag_mul,show r.v p*w.u i*v.v p=r.v p*v.u i by
    have iv:=Field.inv_mul_cancel t
    change r.v p*((v.v p)⁻¹*v.u i)*v.v p=_
    grind]
  rw [show 2*a*rad (v.v p)=2*rad (v.v p)*a by grind]
  exact Std.le_trans y₂ (Std.le_of_lt y₁)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem reset_zero (p:V) (r h:Mode V K) (k:h.v p=1):
    (reset r h (r.v p)).v p=0:=by
  simp only [reset,k]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem reset_quiet (q:Quiet s h) (a:K) (r:Mode V K):
    ∀i∈s,(reset r h a).u i=r.u i:=by
  intro i v
  simp only [reset,q i v]
  grind

theorem reset_small (w:Small s r a) (f:∀i∈s,rad (b*h.u i)≤2*a):
    Small s (reset r h b) (3*a):=by
  intro i v
  have u:=w i v
  have z:=f i v
  have x:=rad_sub (r.u i) (b*h.u i)
  change rad (r.u i-b*h.u i)≤_
  grind only

end Compression
end Ridge
end
end Aperture101.Motion
