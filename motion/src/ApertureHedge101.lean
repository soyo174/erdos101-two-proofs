import ApertureWinnow101
/- A single ordinary condition number replaces all transverse-stack separation assumptions. -/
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


theorem remote_ease (l:Remote s X Y U₀ V₀ Z₀ H ε) (h:H≤D) (e:η≤ε):
    Remote s X Y U₀ V₀ Z₀ D η:=by
  intro M A
  apply Nat.le_trans (l M A)
  apply Nat.mul_le_mul h
  exact count_mono _ (fun i _ v z=>v (low_widen e i z))

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Family.drop (g:Family t X (List.finRange (q₀+1+1+1)) Z σ τ R δ):
    Family t X (List.finRange (q₀+1+1)) (rest Z) (rest σ) (rest τ) R δ:=
  ⟨fun i _=>g.lines i.succ (List.mem_finRange _),fun i _=>g.sizes i.succ (List.mem_finRange _)⟩

theorem climb (q:Raw s t X Y W R) (jp:0<J) (rp:1≤R)
    (g:Strong s t J) (h:Height s t X Y W) (n:2≤s.length)
    (dp:0<δ) (hq:4*J≤H) (ed:ε≤δ)
    (b:∀M:K,0≤M→let E:=δ+R*M;1≤C*E→M≤C*shrink R (C*E*δ) δ→False)
    (l:Guarded s X Y Y₁ (4*J) C)
    (f:Family t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ R δ):
    Rungs s X Y H ε q₀ Y₁:=by
  induction q₀ with
  | zero=>exact trivial
  | succ a ih=>
    rw [Rungs]
    exact ⟨ih l.drop f.drop,remote_ease (recenter q jp rp g h n dp l f.drop b) hq ed⟩

theorem smaller (a:0<ε) (b:0<δ):∃η:K,0<η ∧ η≤ε ∧ η≤δ:=by
  by_cases c:ε≤δ
  · exact ⟨ε,a,Std.le_refl _,c⟩
  exact ⟨δ,b,by grind,Std.le_refl _⟩

theorem erect (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (cl:1≤C):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{q:Nat} {s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K} {H:Nat} {ε:K},
      N≤s.length→Raw s t x y W R→Strong s t J→Height s t x y W→
      4*J≤H→ε≤δ→Family t x (List.finRange (q+1+1)) Z σ τ R δ→Locked s x y Z C→
      Rungs s x y H ε q Z:=by
  obtain ⟨N,_,δ,p,A,l,h⟩:=guard law cg bar cp rp jp (by omega:0<4*J) cl
  obtain ⟨η,b,u⟩:=allowance l rp
  obtain ⟨z,t,d,f⟩:=smaller p b
  refine ⟨N+2,by omega,z,t,?_⟩
  intro q s T x y W Z σ τ H ε n r g h₀ j w a c
  exact climb r jp rp g h₀ (by omega) b j (Std.le_trans w f) u
    (h (by omega) r g (a.widen d) c) (a.widen f)

theorem locked_spray (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (ep:0<ε) (cl:1≤C) (H k m q:Nat):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→Near t X U V₀ W W₀ δ→
      (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
      (∀i,∀p∈s,rad (Z p i)≤1)→Family t X (List.finRange (q+1+1)) Z σ τ R δ→
      Locked s X Y Z C→
      Remote s X Y U V₀ (fun p=>tones (Z p)) H ε→∀F:ChartCoef K,presented (ilist m (7+2*q)) F→
      D*count t (fun e=>Box δ (script m F (long7 k X W W₀ σ τ e)))<s.length^2:=by
  obtain ⟨M,_,η,g,u⟩:=erect law cg bar cp rp jp cl
  obtain ⟨γ,p,e,a⟩:=smaller ep g
  obtain ⟨N,_,ρ,q₁,h⟩:=spray law cg bar cp rp jp dp p (H+4*J) k m q
  obtain ⟨δ,z,c,d⟩:=smaller q₁ g
  refine ⟨M+N+1,by omega,δ,z,?_⟩
  intro s T x y U V₀ W W₀ Z σ τ n r j v y₁ y₂ b₁ b₂ y₃ y₄ y₅ w F i
  have f:=u (by omega) r j v (show 4*J≤H+4*J by omega) a (y₄.widen d) y₅
  have a₀:=h (by omega) r j v (y₁.widen c) y₂ b₁ b₂
    ⟨y₃,y₄.widen c,f⟩ (remote_ease w (by omega) e) F i
  apply Nat.lt_of_le_of_lt _ a₀
  apply Nat.mul_le_mul_left
  exact count_mono _ (fun _ _ k=>k.widen c)

end Slurry
end Ridge
end
end Aperture101.Motion
