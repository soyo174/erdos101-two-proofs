import ApertureDistill101
/- Ordinary linear frame conditioning, only for the coefficients of auxiliary scalar columns. -/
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

def mix : List K→List K→K
  | a::w,b::v=>a*b+mix w v
  | _,_=>0

def load (w:List K) (q:Nat):K:=
  match w,q with
  | a::w,q+1=>rad a+load w q
  | _,_=>0

theorem load_nonneg (w:List K) (q:Nat):0≤load w q:=by
  induction w generalizing q with
  | nil=>simp [load]
  | cons x w ih=>
    cases q with
    | zero=>simp [load]
    | succ q=>rw [load];have:=ih q;have:=mag_nonneg x;grind

def curve (X Y:V→K) (Z:V→List K) (a b c:K) (w:List K):V→K:=
  fun p=>a+b*X p+c*Y p+mix w (Z p)

/-- Only the sum of absolute auxiliary coefficients must be controlled.
The exact variables 1,x,y are exempt. -/
def Locked (s:List V) (X Y:V→K) (Z:V→Fin (q₀+1+1)→K) (C:K):Prop:=
  ∀a b c:K,∀w:List K,∀M:K,
    (∀p∈s,rad (curve X Y (fun p=>tones (Z p)) a b c w p)≤M)→load w q₀≤C*M

/-- Coefficient and sup control on any large subset. -/
def Guarded (s:List V) (X Y:V→K) (Z:V→Fin (q₀+1+1)→K) (B:Nat) (C:K):Prop:=
  ∀a b c:K,∀w:List K,∀M:K,
    let z:=curve X Y (fun p=>tones (Z p)) a b c w
    s.length≤B*count s (fun i=>rad (z i)≤M)→load w q₀≤C*M ∧ ∀p∈s,rad (z p)≤C*M

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem tones_head (Z:V→Fin (q₀+1+1+1)→K) (p:V):
    tones (Z p)=first Z p::tones (rest Z p):=by
  simp only [tones,first,extra,rest,List.finRange_succ,List.map_map,
    Function.comp_def,List.map_cons]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem curve_head (X Y:V→K) (Z:V→Fin (q₀+1+1+1)→K)
    (a b c d:K) (w:List K) (p:V):
    curve X Y (fun p=>tones (Z p)) a b c (d::w) p=
      curve X Y (fun p=>tones (rest Z p)) a b c w p+d*first Z p:=by
  simp only [curve,tones_head,mix]
  grind

theorem Guarded.drop (g:Guarded s X Y Z B C):
    Guarded s X Y (rest Z) B C:=by
  intro a b c w M
  have v:=g a b c (0::w) M
  simpa only [curve_head,Semiring.zero_mul,Semiring.add_zero,load,
    show rad (0:K)=0 by unfold rad;grind,show ∀x:K,0+x=x by intro;grind] using v

theorem mix_soft (_fp:0≤δ) (w:List K) (l:List ι) (y σ τ:ι→K) (x:K)
    (z:∀i∈l,Box δ (y i-(σ i*x+τ i))):
    rad (mix w (l.map y)-(mix w (l.map σ)*x+mix w (l.map τ)))≤load w l.length*δ:=by
  induction w generalizing l with
  | nil=>simp only [mix,load];unfold rad;grind
  | cons a w ih=>
    cases l with
    | nil=>simp only [List.map_nil,List.length_nil,mix,load];unfold rad;grind
    | cons i l=>
      have h:=ih l (fun j u=>z j (List.mem_cons_of_mem _ u))
      have v:=product (Std.le_refl (rad a)) ((rad_box ..).mpr (z i (by simp)))
      have g:=plus v h
      simp only [List.map_cons,mix,List.length_cons,load]
      rw [show a*y i+mix w (l.map y)-((a*σ i+mix w (l.map σ))*x+(a*τ i+mix w (l.map τ)))=
        a*(y i-(σ i*x+τ i))+(mix w (l.map y)-(mix w (l.map σ)*x+mix w (l.map τ))) by grind]
      exact Std.le_trans g (by grind)

theorem curve_soft (fp:0≤δ) (u:Raw s t X Y W R)
    (g:Family t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ R δ)
    (a b c:K) (w:List K):
    ∃G:Quad V→K×K,Soft t X (curve X Y (fun p=>tones (Y₁ p)) a b c w) G (load w q₀*δ):=by
  let l:=extra q₀
  refine ⟨fun e=>(b+c*(W e).1+mix w (l.map fun i=>σ₁ e i.succ),
    a+c*(W e).2+mix w (l.map fun i=>τ₁ e i.succ)),?_⟩
  intro e h i
  have z:=mix_soft fp w l (fun j=>Y₁ (name i e) j.succ) (fun j=>σ₁ e j.succ)
    (fun j=>τ₁ e j.succ) (X (name i e)) (fun j _=>g.lines j.succ (List.mem_finRange _) e h i)
  rw [show l.length=q₀ by simp [l,extra]] at z
  rw [←rad_box]
  unfold curve
  rw [linked u h i]
  apply Std.le_trans _ z
  unfold tones l
  dsimp
  exact Std.le_of_eq (congrArg rad (by grind))

end Slurry
end Ridge
end
end Aperture101.Motion
