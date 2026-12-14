import ApertureWillow101
/- Appending one norm-separated approximate scalar lift costs only a controlled condition factor. -/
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

def insert (u:ι→K) (A:ι→Fin q₀→K):ι→Fin (q₀+1)→K:=
  fun i j=>Fin.cases (motive:=fun _=>K) (u i) (A i) j

def pad (A:ι→Fin q₀→K):ι→Fin (q₀+1+1)→K:=
  insert (fun _=>0) (insert (fun _=>0) A)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem pad_tones (A:ι→Fin q₀→K) (i:ι):
    tones (pad A i)=(List.finRange q₀).map (A i):=by
  simp [tones,extra,pad,insert,Function.comp_def]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem pad_head (A:ι→Fin q₀→K) (u:ι→K) (i:ι):
    tones (pad (insert u A) i)=u i::tones (pad A i):=by
  rw [pad_tones,pad_tones,List.finRange_succ]
  simp [insert,Function.comp_def]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem mix_mul (a:K) (w r:List K):
    mix (w.map fun t=>a*t) r=a*mix w r:=by
  induction w generalizing r with
  | nil=>simp only [List.map_nil,mix];grind
  | cons t w ih=>
    cases r with
    | nil=>simp only [List.map_cons,mix];grind
    | cons x r=>
      rw [List.map_cons,mix,mix,ih]
      grind

def apart (s:List V) (x y z:V→K) (A:V→Fin q₀→K) (ε:K):Prop:=
  ∀a b c:K,∀w:List K,∃p∈s,ε≤rad (z p+curve x y (fun i=>tones (pad A i)) a b c w p)

theorem split_coeff (t:apart s X Y z₁ A₂ ε)
    (j:0≤E₀) (_ep:0<ε) (q:0<μ) (eq:μ*ε=1)
    (r:∀p∈s,rad (curve X Y (fun i=>tones (pad A₂ i)) a b c w₁ p+d*z₁ p)≤E₀):
    rad d≤μ*E₀:=by
  have a₀:=OrderedRing.mul_nonneg (Std.le_of_lt q) j
  by_cases dx:d=0
  · rw [dx];unfold rad;grind
  obtain ⟨p,m,h⟩:=t (d⁻¹*a) (d⁻¹*b) (d⁻¹*c) (w₁.map fun v=>d⁻¹*v)
  have o:=OrderedRing.mul_le_mul_of_nonneg_left h (mag_nonneg d)
  rw [←mag_mul] at o
  unfold curve at o
  rw [mix_mul,show d*(z₁ p+
      (d⁻¹*a+d⁻¹*b*X p+d⁻¹*c*Y p+d⁻¹*mix w₁ (tones (pad A₂ p))))=
      a+b*X p+c*Y p+mix w₁ (tones (pad A₂ p))+d*z₁ p by grind] at o
  have x:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans o (r _ m)) (Std.le_of_lt q)
  rwa [show μ*(rad d*ε)=μ*ε*rad d by grind,eq,Semiring.one_mul] at x

theorem add_lock (l:Locked s X Y (pad A₂) C)
    (n:0<s.length) (cl:1≤C) (a₁:∀i∈s,rad (z₁ i)≤1)
    (t:apart s X Y z₁ A₂ ε)
    (ep:0<ε) (q:0<μ) (eq:μ*ε=1):
    Locked s X Y (pad (insert z₁ A₂)) (μ+C*(1+μ)):=by
  intro a b c w M f
  obtain ⟨i,u⟩:=List.exists_mem_of_ne_nil s (by intro h;rw [h] at n;simp at n)
  have j:=Std.le_trans (mag_nonneg _) (f _ u)
  cases w with
  | nil=>
    have z:=OrderedRing.mul_pos (show 0<C by grind) (show 0<1+μ by grind)
    simp only [load]
    exact OrderedRing.mul_nonneg (by grind) j
  | cons d w=>
    let A:=curve X Y (fun i=>tones (pad A₂ i)) a b c w
    have h (p:V) (m:p∈s):rad (A p+d*z₁ p)≤M:=by
      have g:=f p m
      unfold A curve
      unfold curve at g
      simp only [pad_head,mix] at g
      apply Std.le_trans _ g
      exact Std.le_of_eq (congrArg rad (by grind))
    have b₀:=split_coeff t j ep q eq h
    have v:=l a b c w (M+μ*M) (fun p m=>by
      have x:=diff (h p m) (product b₀ (a₁ _ m))
      rw [show A p+d*z₁ p-d*z₁ p=A p by grind,Semiring.mul_one] at x
      exact x)
    rw [load]
    grind

end Slurry
end Ridge
end
end Aperture101.Motion
