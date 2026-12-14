import ApertureLace101
/- Uniform transfer package for a data-dependent soft frame. Fixing a positive target per rank and condition is allowed prior to choosing a basis. -/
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

variable {G₀:V→List K} {w₁ w₂ w₃:List K} {A₂:V→Fin q₀→K} {σ₃ τ₃:Quad V→Fin q₀→K}
  {A₃:Quad V→K×K} {B₁ B₂:K}

variable {Ω:(V→K)→Prop} {φ:Nat→K→K} {rate₀:Nat→K}

def Diffuse (s:List V) (t:List (Quad V)) (X Y:V→K) (W:Quad V→K×K)
    (A:V→Fin q₀→K) (σ τ:Quad V→Fin q₀→K) (R ε δ:K) (H D k m:Nat):Prop:=
  (∀F:ChartCoef K,presented (ilist m (5+2*q₀)) F→D*count t (fun e=>
    Box δ (script m F (long5 k X W (pad σ) (pad τ) e)))<s.length^2) ∧
  ∀U V₀:V→K,∀W₀:Quad V→K×K,Near t X U V₀ W W₀ δ→
  (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W₀ R→
  Remote s X Y U V₀ (fun p=>tones (pad A p)) H ε→
  ∀F:ChartCoef K,presented (ilist m (7+2*q₀)) F→D*count t (fun e=>
    Box δ (script m F (long7 k X W W₀ (pad σ) (pad τ) e)))<s.length^2

def Grace (V:Type) (R B ε:K) (J H D k m:Nat) (q:Nat) (C:K) (N:Nat) (δ:K):Prop:=
  ∀{s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K}
    {A:V→Fin q→K} {σ τ:Quad V→Fin q→K} {Ω:(V→K)→Prop} {η:K},
    N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→
    0≤η→η≤δ→Wing s t X Y Ω η C A σ τ→
    Diffuse s t X Y W A σ τ B ε δ H D k m

theorem grace (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (ep:0<ε) (cl:1≤C) (bp:4+4*R≤B₀) (H k m q:Nat):
    ∃N:Nat,∃δ:K,0<δ ∧
      ∀M:Nat,M≥N→∀η:K,η≤δ→Grace V R B₀ ε J H D k m q C M η:=by
  have w:1≤B₀:=by grind
  obtain ⟨N,_,δ,p,h⟩:=orbit law cg bar cp w jp dp cl k m q
  obtain ⟨N',_,δ',p',h'⟩:=locked_spray law cg bar cp w jp dp ep cl H k m q
  obtain ⟨z,u,v,g⟩:=smaller p p'
  obtain ⟨r,r₀,a,b⟩:=smaller u (show (0:K)<1 by grind)
  refine ⟨N+N',r,r₀,?_⟩
  intro M f ξ y s t X Y W A σ τ Ω η n j d m₀ o o₁ l
  have l₁:=l.family j rp o (Std.le_trans o₁ (Std.le_trans y b))
  have l₂:Family t X (List.finRange (q+1+1)) (pad A) (pad σ) (pad τ) B₀ η:=by
    refine ⟨l₁.lines,?_⟩
    intro i t e m
    obtain ⟨p,q⟩:=l₁.sizes i t e m
    exact ⟨p.widen bp,q.widen bp⟩
  have dx:ξ≤δ:=Std.le_trans y (Std.le_trans a v)
  have dy:ξ≤δ':=Std.le_trans y (Std.le_trans a g)
  have raw:Raw s t X Y W B₀:=⟨j.gr,j.th,j.sh,j.gp,fun i m=>(j.bx _ m).widen (by grind)⟩
  have cap:bounded t W B₀:=by
    intro e m
    obtain ⟨p,q⟩:=(ceiling j m₀ rp).2 e m
    exact ⟨p.widen bp,q.widen bp⟩
  constructor
  · intro F hₚ
    have h₁:=h F hₚ (by omega) raw d m₀ cap l.scale (l₂.widen (Std.le_trans o₁ dx)) l.locked
    apply Nat.lt_of_le_of_lt _ h₁
    apply Nat.mul_le_mul_left
    exact count_mono _ (fun _ _ h=>h.widen dx)
  intro U V₀ W₀ c v₀ r v₁ F hₚ
  have k₁:=h' (by omega) raw d m₀ (c.widen dy) v₀ cap r l.scale
    (l₂.widen (Std.le_trans o₁ dy)) l.locked v₁ F hₚ
  apply Nat.lt_of_le_of_lt _ k₁
  apply Nat.mul_le_mul_left
  exact count_mono _ (fun _ _ h=>h.widen dy)

end Slurry
end Ridge
end
end Aperture101.Motion
