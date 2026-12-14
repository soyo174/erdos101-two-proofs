import ApertureCord101
/- The approximation tolerance can be set after the actual anti-concentration threshold is known, with rank cap independent of either. -/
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

theorem cost_inc (g:Rate φ) (a:k≤n):cost φ k≤cost φ n:=by
  induction n with
  | zero=>have e:k=0:=by omega
          rw [e];exact Std.le_refl _
  | succ n ih=>
    by_cases b:k=n+1
    · rw [b];exact Std.le_refl _
    apply Std.le_trans (ih (by omega))
    have u:=cost_ge g n
    have p:=(inverse_bill (g n _ u)).1
    have:=OrderedRing.mul_pos (show 0<cost φ n by grind) p
    rw [cost]
    grind

def Budget (h:Nat→K→K→K):Prop:=∀q C ε,1≤C→0<ε→0<h q C ε

theorem adaptive (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J):
    ∃r:Nat,0<r ∧
    ∀{D:Nat} {ε B:K},0<D→0<ε→4+4*R≤B→∀H k m:Nat,
    ∃θ:Nat→K→K,Rate θ ∧ ∀h:Nat→K→K→K,Budget h→
    ∃N:Nat,0<N ∧ ∃M δ:K,0<δ ∧ δ≤1 ∧
    ∀{s:List V} {t:List (Quad V)} {X Y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→
      ∀η:K,0≤η→η≤δ→∀Ω:(V→K)→Prop,
      ∃q:Nat,q<r ∧ ∃C:K,1≤C ∧ C≤M ∧ δ≤θ q C ∧
      ∃A:V→Fin q→K,∃σ τ:Quad V→Fin q→K,
        Wing s t X Y Ω η C A σ τ ∧ Screen s t X Y Ω η (h q C (θ q C)) A ∧
        Diffuse s t X Y W A σ τ B ε (θ q C) H D k m:=by
  obtain ⟨r,rp₀,f⟩:=treasure (V:=V) cp R J rp
  refine ⟨r,rp₀,?_⟩
  intro D ε B d e b H k m
  have choose₀ (q:Nat) (C:K):
      ∃a:K,0<a ∧ ∃n:Nat,1≤C→Grace V R B ε J H D k m q C n a:=by
    by_cases l:1≤C
    · obtain ⟨n,a,p,v⟩:=grace law cg bar cp rp jp d e l b H k m q
      exact ⟨a,p,n,fun _=>v n (Nat.le_refl _) _ (Std.le_refl _)⟩
    exact ⟨1,by grind,0,fun t=>False.elim (l t)⟩
  let θ:=fun q C=>(choose₀ q C).choose
  have a (q:Nat) (C:K):0<θ q C:=(choose₀ q C).choose_spec.1
  refine ⟨θ,fun q C _=>a q C,?_⟩
  intro h g
  let ν:=fun q C=>h q C (θ q C)
  have v:Rate ν:=fun q C j=>g q C _ j (a q C)
  obtain ⟨η,ηp,ηc,u⟩:=f ν v
  let L:=cost ν
  let N:=fun i=>((choose₀ i (L i)).choose_spec.2).choose
  have j:=marshal (P:=fun q M δ=>N q≤M ∧ δ≤θ q (L q)) r
    (fun q _=>⟨_,_,a q (L q),fun _ h _ t=>⟨h,t⟩⟩)
  obtain ⟨n,z,lp,l⟩:=j
  obtain ⟨δ,dp,dl,dd⟩:=smaller ηp lp
  refine ⟨n+2,by omega,L r,δ,dp,Std.le_trans dl ηc,?_⟩
  intro s t X Y W y₀ y₁ y₂ y₃ δ₀ b₁ b₂ Ω
  obtain ⟨q,p,A,σ,τ,w,c⟩:=u δ₀ b₁ (Std.le_trans b₂ dl) (by omega) y₁ y₂ Ω
  obtain ⟨np,t₀⟩:=l q (by omega) s.length (by omega) δ dd
  have k₁:1≤L q:=cost_ge v q
  have gl:Grace V R B ε J H D k m q (L q) (N q) (θ q (L q)):=((choose₀ q (L q)).choose_spec.2).choose_spec k₁
  exact ⟨q,p,L q,k₁,cost_inc v (by omega),t₀,A,σ,τ,w,c,
    gl np y₁ y₂ y₃ b₁ (Std.le_trans b₂ t₀) w⟩

end Slurry
end Ridge
end
end Aperture101.Motion
