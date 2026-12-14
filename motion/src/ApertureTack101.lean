import AperturePalms101
/- Build a conditioned array by adjoining any further separated column from an arbitrary prescribed class. -/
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

def Good (s:List V) (t:List (Quad V)) (X:V→K) (Ω:(V→K)→Prop) (δ:K)
    (z:V→K) (G:Quad V→K×K):Prop:=
  Ω z ∧ (∀i∈s,rad (z i)≤1) ∧ Soft t X z G δ

structure Wing (s:List V) (t:List (Quad V)) (X Y:V→K) (Ω:(V→K)→Prop) (δ C:K)
    (A:V→Fin q₀→K) (σ τ:Quad V→Fin q₀→K):Prop where
  locked:Locked s X Y (pad A) C
  columns:∀i:Fin q₀,Good s t X Ω δ (fun p=>A p i) (fun e=>(σ e i,τ e i))

def Screen (s:List V) (t:List (Quad V)) (X Y:V→K) (Ω:(V→K)→Prop) (δ ε:K)
    (A:V→Fin q₀→K):Prop:=
  ∀z G,Good s t X Ω δ z G→∃a b c:K,∃w:List K,
    ∀p∈s,rad (z p+curve X Y (fun i=>tones (pad A i)) a b c w p)<ε

theorem Wing.start (n:0<s.length):
    Wing s t X Y Ω δ 1 (fun _ (_:Fin 0)=>(0:K)) (fun _ _=>0) (fun _ _=>0):=by
  refine ⟨?_,fun i=>Fin.elim0 i⟩
  intro a b c w M h
  obtain ⟨p,m⟩:=List.exists_mem_of_ne_nil s (by intro q;rw [q] at n;simp at n)
  have r:=Std.le_trans (mag_nonneg _) (h _ m)
  cases w <;> simp only [load] <;> grind

theorem Wing.next (l:Wing s t X Y Ω δ C A₂ σ₃ τ₃) (n:0<s.length) (cl:1≤C)
    (ep:0<ε) (q:0<μ) (v:μ*ε=1)
    (f:¬Screen s t X Y Ω δ ε A₂):
    ∃A:V→Fin (q₀+1)→K,∃σ τ:Quad V→Fin (q₀+1)→K,
      Wing s t X Y Ω δ (μ+C*(1+μ)) A σ τ:=by
  obtain ⟨z,G,g,u⟩:∃z G,Good s t X Ω δ z G ∧ apart s X Y z A₂ ε:=by
    apply Classical.byContradiction
    intro a
    apply f
    intro z G v
    apply Classical.byContradiction
    intro r
    apply a
    refine ⟨z,G,v,?_⟩
    intro b c d w
    apply Classical.byContradiction
    intro no
    apply r
    exact ⟨b,c,d,w,fun p m=>by apply Classical.byContradiction; intro h;exact no ⟨p,m,by grind⟩⟩
  refine ⟨insert z A₂,insert (fun e=>(G e).1) σ₃,insert (fun e=>(G e).2) τ₃,
    add_lock l.locked n cl g.2.1 u ep q v,?_⟩
  intro i
  induction i using Fin.cases with
  | zero=>simpa only [insert,Fin.cases_zero] using g
  | succ i=>simpa only [insert,Fin.cases_succ] using l.columns i

theorem Wing.scale (l:Wing s t X Y Ω δ C A₂ σ₃ τ₃):
    ∀i,∀p∈s,rad (pad A₂ p i)≤1:=by
  intro i p m
  induction i using Fin.cases with
  | zero=>simp only [pad,insert,Fin.cases_zero];unfold rad;grind
  | succ i=>
    induction i using Fin.cases with
    | zero=>simp only [pad,insert,Fin.cases_zero,Fin.cases_succ];unfold rad;grind
    | succ i=>simpa only [pad,insert,Fin.cases_succ] using (l.columns i).2.1 p m

theorem Wing.family (l:Wing s t X Y Ω δ C A₂ σ₃ τ₃)
    (r:Raw s t X Y W R) (rp:1≤R) (dp:0≤δ) (ds:δ≤1):
    Family t X (List.finRange (q₀+1+1)) (pad A₂) (pad σ₃) (pad τ₃) (4+4*R) δ:=by
  have y:Soft t X (fun _=>0) (fun _=>(0,0)) δ:=by
    intro e _ i
    unfold Box
    dsimp
    grind
  have f (i:Fin (q₀+1+1)):
      Soft t X (fun p=>pad A₂ p i) (fun e=>(pad σ₃ e i,pad τ₃ e i)) δ:=by
    induction i using Fin.cases with
    | zero=>simpa only [pad,insert,Fin.cases_zero] using y
    | succ i=>
      induction i using Fin.cases with
      | zero=>simpa only [pad,insert,Fin.cases_succ,Fin.cases_zero] using y
      | succ i=>simpa only [pad,insert,Fin.cases_succ] using (l.columns i).2.2
  exact ⟨fun i _=>f i,fun i _=>(f i).capped r
    (fun p m=>(rad_box _ _).mp (l.scale i p m)) ds rp⟩

theorem ceiling (r:Raw s t X Y W R) (v:Height s t X Y W) (rp:1≤R):
    Raw s t X Y W (4+4*R) ∧ bounded t W (4+4*R):=by
  have f:Soft t X Y W 0:=by
    intro e m i
    rw [linked r m i]
    unfold Box
    grind
  exact ⟨⟨r.gr,r.th,r.sh,r.gp,fun _ m=>(r.bx _ m).widen (by grind)⟩,
    f.capped r v.small (by grind) rp⟩

end Slurry
end Ridge
end
end Aperture101.Motion
