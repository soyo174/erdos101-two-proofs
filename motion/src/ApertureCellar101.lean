import ApertureGridiron101
/- Ordinary relative sup conditioning controls all large subsets. The cost is independent of the lift dimension. -/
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

theorem tallest (f:V→K) (ns:0<s.length):
    ∃p∈s,∀i∈s,rad (f i)≤rad (f p):=by
  induction s with
  | nil=>simp at ns
  | cons a l ih=>
    by_cases h:0<l.length
    · obtain ⟨p,m,v⟩:=ih h
      by_cases r:rad (f a)≤rad (f p)
      · exact ⟨p,List.mem_cons_of_mem a m,fun i t=>by
          rcases List.mem_cons.mp t with rfl|t
          · exact r
          exact v i t⟩
      exact ⟨a,by simp,fun i t=>by
        rcases List.mem_cons.mp t with rfl|t
        · exact Std.le_refl _
        exact Std.le_trans (v i t) (by grind)⟩
    have eq:l=[]:=List.length_eq_zero_iff.mp (by omega)
    simp [eq]

theorem scaled (h:Soft t X z₁ W₀ ε) (p:0≤a):
    Soft t X (fun i=>a*z₁ i) (fun e=>(a*(W₀ e).1,a*(W₀ e).2)) (a*ε):=by
  intro e m i
  have d:=product (show rad a≤a by unfold rad;grind) ((rad_box ..).mpr (h e m i))
  rw [←rad_box]
  have v:a*z₁ (name i e)-(a*(W₀ e).1*X (name i e)+a*(W₀ e).2)=
      a*(z₁ (name i e)-((W₀ e).1*X (name i e)+(W₀ e).2)):=by grind
  rw [v]
  exact d

theorem guard (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (bp:0<B) (cl:1≤C):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∃A:K,1≤A ∧
    ∀{q:Nat} {s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→
      Family t x (List.finRange (q+1+1)) Z σ τ R δ→Locked s x y Z C→Guarded s x y Z B A:=by
  obtain ⟨N,np,η,ep,h⟩:=Array101.Ripple.force law cg bar cp R J B rp jp bp
  obtain ⟨δ,dp,v⟩:=scale_down (show 0<C by grind) ep
  obtain ⟨A,ap,r⟩:=scale_down ep (show 0<C by grind)
  refine ⟨N,np,δ,dp,A+1,by grind,?_⟩
  intro q s t x y W Z σ τ n g u f l a b c w M z d
  have mp:0≤M:=by
    apply Classical.byContradiction
    intro no
    have zero:count s (fun i=>rad (z i)≤M)=0:=count_zero (fun i _=>by have:=mag_nonneg (z i);grind)
    rw [zero,Nat.mul_zero] at d
    omega
  obtain ⟨p,m,hp⟩:=tallest (s:=s) z (by omega)
  have lp:load w q≤C*rad (z p):=l a b c w _ hp
  have zp:=mag_nonneg (z p)
  have bound:η*rad (z p)≤M:=by
    by_cases e:rad (z p)=0
    · rw [e,Semiring.mul_zero]; exact mp
    obtain ⟨μ,j,eq⟩:=scale_down (show 0<rad (z p) by grind) (show (0:K)<1 by grind)
    obtain ⟨G,d₁⟩:=curve_soft (Std.le_of_lt dp) g f a b c w
    have val (i:V):rad (μ*z i)=μ*rad (z i):=by rw [mag_mul,show rad μ=μ by unfold rad;grind]
    have rate:μ*(load w q*δ)≤η:=by
      have h₁:=OrderedRing.mul_le_mul_of_nonneg_left
        (OrderedRing.mul_le_mul_of_nonneg_right lp (Std.le_of_lt dp)) (Std.le_of_lt j)
      rw [show μ*(C*rad (z p)*δ)=(μ*rad (z p))*(δ*C) by grind,eq,v] at h₁
      grind
    have k:=h n g u ((scaled d₁ (Std.le_of_lt j)).widen rate)
      (fun i t=>by
        rw [←rad_box]
        change rad (μ*z i)≤1
        rw [val]
        exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left (hp _ t) (Std.le_of_lt j))
          (Std.le_of_eq eq))
      ⟨p,m,by change 1≤rad (μ*z p);rw [val,eq]; exact Std.le_refl _⟩
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_gt k
    apply Nat.le_trans d
    apply Nat.mul_le_mul_left
    apply count_mono
    intro i _ e₁
    rw [←rad_box]
    change rad (μ*z i)≤η
    rw [val]
    have d₂:=OrderedRing.mul_le_mul_of_nonneg_left
      (show rad (z i)≤η*rad (z p) by grind) (Std.le_of_lt j)
    rw [show μ*(η*rad (z p))=η*(μ*rad (z p)) by grind,eq] at d₂
    grind
  have h₂:=OrderedRing.mul_le_mul_of_nonneg_left bound (Std.le_of_lt ap)
  rw [←Semiring.mul_assoc,r] at h₂
  have:=OrderedRing.mul_le_mul_of_nonneg_right cl zp
  exact ⟨by grind,fun i v=>by have:=hp _ v;grind⟩

end Slurry
end Ridge
end
end Aperture101.Motion
