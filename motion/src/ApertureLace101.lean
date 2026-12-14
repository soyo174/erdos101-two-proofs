import ApertureTack101
import ApertureHalyard101
/- Greedy near-basis at any prescribed accuracy depending on the extracted rank and its own conditioning. -/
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

def Rate (φ:Nat→K→K):Prop:=∀q C,1≤C→0<φ q C

def cost (φ:Nat→K→K):Nat→K
  | 0=>1
  | n+1=>
    let C:=cost φ n
    let μ:=(φ n C)⁻¹
    μ+C*(1+μ)

theorem inverse_bill (e:0<ε):0<ε⁻¹ ∧ ε⁻¹*ε=1:=by
  obtain ⟨a,p,q⟩:=scale_down e (show (0:K)<1 by grind)
  have d:a=ε⁻¹:=by grind
  rw [←d]; exact ⟨p,q⟩

theorem cost_ge (h:Rate φ) (n:Nat):1≤cost φ n:=by
  induction n with
  | zero=>rw [cost];exact Std.le_refl _
  | succ n ih=>
    have p:=(inverse_bill (h n _ ih)).1
    have:=OrderedRing.mul_pos (show 0<cost φ n by grind) p
    rw [cost];grind

def Covered (s:List V) (t:List (Quad V)) (x y:V→K) (Ω:(V→K)→Prop)
    (m:Nat) (φ:Nat→K→K) (δ:K):Prop:=
  ∃q:Nat,q<m ∧ ∃A:V→Fin q→K,∃σ τ:Quad V→Fin q→K,
    Wing s t x y Ω δ (cost φ q) A σ τ ∧ Screen s t x y Ω δ (φ q (cost φ q)) A

theorem climb_to (r:Raw s t X Y W R) (n:0<s.length) (rp:1≤R)
    (g:Rate φ) {F:List V} (hp:Detect s F t X L) (fm:F.length<m)
    (dp:0≤δ) (u:δ≤1) (tiny:cost φ m*L*δ<1) (k:Nat) (a:q₀+k=m)
    (y:Wing s t X Y Ω δ (cost φ q₀) A₂ σ₃ τ₃):Covered s t X Y Ω m φ δ:=by
  induction k generalizing q₀ with
  | zero=>
    have b:q₀=m:=by omega
    subst m
    have r':Raw s t X Y W (4+4*R):=
      ⟨r.gr,r.th,r.sh,r.gp,fun i p=>(r.bx i p).widen (by grind)⟩
    have:=cap r' y.locked (y.family r rp dp u) hp dp tiny
    omega
  | succ k ih=>
    by_cases h:Screen s t X Y Ω δ (φ q₀ (cost φ q₀)) A₂
    · exact ⟨q₀,by omega,A₂,σ₃,τ₃,y,h⟩
    have p:=g q₀ _ (cost_ge g q₀)
    obtain ⟨v,e⟩:=inverse_bill p
    obtain ⟨A,σ,τ,j⟩:=y.next n (cost_ge g q₀) p v e h
    exact ih (q₀:=q₀+1) (by omega) j

theorem treasure (cp:Supremum K) (R:K) (J:Nat) (rp:1≤R):
    ∃m:Nat,0<m ∧ ∀φ:Nat→K→K, Rate φ→∃η:K,0<η ∧ η≤1 ∧
    ∀δ:K,0≤δ→δ≤η→∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      2≤s.length→Raw s t x y W R→Strong s t J→
      ∀Ω:(V→K)→Prop,Covered s t x y Ω m φ δ:=by
  obtain ⟨m,L,lp,g⟩:=Array101.Ripple.anchors (V:=V) cp R J rp
  refine ⟨m+1,by omega,?_⟩
  intro φ v
  have y:=cost_ge v (m+1)
  have z:=OrderedRing.mul_pos (show 0<cost φ (m+1) by grind) lp
  obtain ⟨a,q,h⟩:=scale_down (show 0<1+cost φ (m+1)*L by grind) (show (0:K)<1 by grind)
  have c:=OrderedRing.mul_pos z q
  have j:a≤1:=by grind
  refine ⟨a,q,j,?_⟩
  intro δ p u s t x y W n r l Ω
  obtain ⟨F,_,k,f⟩:=g n r l
  have small:cost φ (m+1)*L*δ<1:=by
    have:=OrderedRing.mul_le_mul_of_nonneg_left u (Std.le_of_lt z)
    grind
  exact climb_to r (by omega) rp v (F:=F) f (by omega) p (Std.le_trans u j)
    small (m+1) (by omega) (Wing.start (by omega))

end Slurry
end Ridge
end
end Aperture101.Motion
