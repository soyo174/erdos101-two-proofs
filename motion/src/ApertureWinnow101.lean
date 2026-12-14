import ApertureBarley101
import ApertureCellar101
/- A new soft scalar axis cannot agree with an augmented projective motion on most labels under ordinary conditioning. -/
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

open Array101.Meadow (seen)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem majority {ok:V→Prop} (jp:0<J)
    (few:4*J*count s (fun i=>¬ok i)<s.length):
    (∃p∈s,ok p) ∧ ∀Q:V→Prop,(∀i∈s,ok i→Q i)→s.length≤4*J*count s Q:=by
  have d:=Array101.Abel.cntSplit s ok
  have c:=Nat.mul_le_mul_right s.length (show 2≤4*J by omega)
  rw [←d,Nat.mul_add,Nat.mul_add] at c
  constructor
  · apply Classical.byContradiction
    intro no
    have f:count s ok=0:=count_zero (fun i m e=>no ⟨i,m,e⟩)
    rw [f,Nat.mul_zero] at c
    omega
  intro Q r
  exact Nat.le_trans (show s.length≤4*J*count s ok by omega)
    (Nat.mul_le_mul_left _ (count_mono s r))

theorem unmask (h:rad (x+y*z)≤δ) (b:rad y≤R) (c:rad z≤L):
    rad x≤δ+R*L:=by
  have u:=diff h (product b c)
  rwa [show x+y*z-y*z=x by grind] at u

theorem recenter (q:Raw s t X Y W R) (jp:0<J) (rp:1≤R)
    (g:Strong s t J) (h:Height s t X Y W) (n:2≤s.length)
    (dp:0<δ) (l:Guarded s X Y Z (4*J) C)
    (f:Family t X (List.finRange (q₀+1+1)) (rest Z) σ₁ τ₁ R δ)
    (b:∀M:K,0≤M→let E:=δ+R*M;1≤C*E→M≤C*shrink R (C*E*δ) δ→False):
    Remote s X Y (fun _=>0) (first Z) (fun p=>tones (rest Z p)) (4*J) δ:=by
  intro M A
  apply Nat.le_of_not_gt
  intro few
  let T:=fun p=>tones (rest Z p)
  let ok:=low (trimX X Y (fun _=>0) T M A) (trimY X Y (first Z) T M A) δ
  change 4*J*count s (fun i=>¬ok i)<s.length at few
  obtain ⟨⟨p,m,v⟩,u⟩:=majority jp few
  let r:=charge X Y T M A 0 p
  let B:=charge X Y T M A r
  let L:=along X Y T M A r
  let G:=outflow X Y (fun i=>tones (Z i)) M A r
  have bp:B p=0:=by simp only [B,r,charge,curve];grind
  have good (i:V) (o:ok i):rad (L i+X i*B i)≤δ ∧ rad (G i+Y i*B i)≤δ:=
    priced X Y Z M A δ r i o
  obtain ⟨j,jm,peak⟩:=tallest (s:=s) B (by omega)
  let S:=rad (B j)
  have sp:0≤S:=mag_nonneg _
  have more:S≤δ+R*S:=by
    have:=OrderedRing.mul_le_mul_of_nonneg_right rp sp
    grind
  let E:=δ+R*S
  have a₁:s.length≤4*J*count s (fun i=>rad (L i)≤E):=
    u _ (fun i hi o=>unmask (good i o).1 ((rad_box ..).mpr (q.bx i hi)) (peak i hi))
  have a₂:s.length≤4*J*count s (fun i=>rad (G i)≤E):=
    u _ (fun i hi o=>unmask (good i o).2 ((rad_box ..).mpr ((h.small i hi).widen rp)) (peak i hi))
  have l₁:=l.drop M.p (M.a+r) M.b (A.map fun u:Rail K=>u.1) E a₁
  have l₂:1≤C*E:=by
    have f₁:=
      (l M.q M.c (M.d+r) ((0-1)::A.map fun u:Rail K=>u.2.1) E a₂).1
    rw [load,show rad (0-1:K)=1 by unfold rad;grind] at f₁
    have:=load_nonneg (A.map fun u:Rail K=>u.2.1) q₀
    grind
  have l₃:=(l.drop (0-r) M.i M.j (A.map fun u:Rail K=>u.2.2) E
    (u _ (fun i hi _=>Std.le_trans (peak i hi) more))).1
  obtain ⟨U,r₁⟩:=curve_soft (Std.le_of_lt dp) q f M.p (M.a+r) M.b (A.map fun u:Rail K=>u.1)
  obtain ⟨V₀,r₂⟩:=curve_soft (Std.le_of_lt dp) q f (0-r) M.i M.j (A.map fun u:Rail K=>u.2.2)
  have u₁:Soft t X L U (C*E*δ):=r₁.widen
    (OrderedRing.mul_le_mul_of_nonneg_right l₁.1 (Std.le_of_lt dp))
  have u₂:Soft t X B V₀ (C*E*δ):=r₂.widen
    (OrderedRing.mul_le_mul_of_nonneg_right l₃ (Std.le_of_lt dp))
  have cost:s.length≤4*J*count s (fun i=>rad (B i)≤shrink R (C*E*δ) δ):=by
    apply fan q g n ok _ few p m v
    intro e he w i eq k
    have z:=narrow_slope q u₁ u₂ he (fun a=>(good _ (w a)).1) k i
    rwa [eq,bp,show B (name k e)-0=B (name k e) by grind] at z
  exact b S sp l₂ ((l.drop (0-r) M.i M.j (A.map fun u:Rail K=>u.2.2) _ cost).2 j jm)

end Slurry
end Ridge
end
end Aperture101.Motion
