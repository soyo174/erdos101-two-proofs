import ApertureWillow101
/- Dimension bottleneck for any conditioned approximate frame via detection anchors. -/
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

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem trim_mix (u:List K) (a:K) (m:L₁.length=L₂.length):
    mix u (List.zipWith (fun x y=>x-a*y) L₁ L₂)=mix u L₁-a*mix u L₂:=by
  induction u generalizing L₁ L₂ with
  | nil=>simp only [mix];grind
  | cons b u ih=>
    cases L₁ <;>cases L₂ <;>simp at m
    · simp only [List.zipWith_nil_left,mix];grind
    rw [List.zipWith_cons_cons,mix,mix,mix,ih m]
    grind

theorem collapse (L:V→List K) (h:∀i,(L i).length=q₀) (m:s.length<q₀):
    ∃w:List K,0<load w q₀ ∧ ∀i∈s,mix w (L i)=0:=by
  induction q₀ generalizing s L with
  | zero=>omega
  | succ n ih=>
    have ne (i:V):L i≠[]:=by have:=h i;intro r;rw [r] at this;simp at this
    let x:=fun i=>(L i).head (ne i)
    let y:=fun i=>(L i).tail
    have yh (i:V):(y i).length=n:=by simp [y,h]
    have eq (i:V):L i=x i::y i:=(List.cons_head_tail (ne i)).symm
    by_cases zero:∀i∈s,x i=0
    · refine ⟨[1],?_,fun i t=>?_⟩
      · simp only [load];unfold rad;grind
      rw [eq,mix,zero i t];simp only [mix];grind
    obtain ⟨p,t,v⟩:∃p∈s,x p≠0:=by
      apply Classical.byContradiction
      intro r
      exact zero (fun i j=>Classical.byContradiction (fun z=>r ⟨i,j,z⟩))
    obtain ⟨l,r,g⟩:=List.append_of_mem t
    have k:(l++r).length<n:=by simp [g] at m;simp;omega
    let a:=fun i=>x i*(x p)⁻¹
    let B:=fun i=>List.zipWith (fun z w=>z-a i*w) (y i) (y p)
    obtain ⟨w,j,d⟩:=ih (s:=l++r) B (fun i=>by simp [B,yh]) k
    let c:=0-(x p)⁻¹*mix w (y p)
    refine ⟨c::w,?_,?_⟩
    · rw [load];have:=mag_nonneg c;grind
    intro i u
    rw [eq,mix]
    have z:mix w (y i)-a i*mix w (y p)=0:=by
      by_cases o:i=p
      · rw [o,show a p=1 by unfold a;grind]
        grind
      have b:i∈l++r:=by simp [g] at u;simp;grind
      have z:=d i b
      unfold B at z
      rwa [trim_mix _ _ (by rw [yh,yh])] at z
    unfold c
    unfold a at z
    grind

def Detect (s F:List V) (t:List (Quad V)) (x:V→K) (C:K):Prop:=
  ∀{z:V→K} {S:Quad V→K×K} {η:K},Soft t x z S η→0≤η→
    (∀j∈F,Box η (z j))→∀j∈s,Box (C*η) (z j)

theorem cap (r:Raw s t X Y W R) (l:Locked s X Y Y₁ C)
    (f:Family t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ R δ)
    {F:List V} (w:Detect s F t X L) (p:0≤δ) (k:C*L*δ<1):q₀≤F.length:=by
  apply Nat.le_of_not_gt
  intro no
  obtain ⟨u,up,v⟩:=collapse (s:=F) (fun i=>tones (Y₁ i)) (fun i=>by simp [tones,extra]) no
  obtain ⟨G,d⟩:=curve_soft p r f 0 0 0 u
  have q:=OrderedRing.mul_nonneg (Std.le_of_lt up) p
  have g:=w d q (fun i m=>by
    unfold curve
    rw [v i m];unfold Box;grind)
  have a:=l 0 0 0 u _ (fun i m=>(rad_box ..).mpr (g i m))
  have y:=OrderedRing.mul_lt_mul_of_pos_right k up
  rw [show C*(L*(load u q₀*δ))=C*L*δ*load u q₀ by grind] at a
  grind

end Slurry
end Ridge
end
end Aperture101.Motion
