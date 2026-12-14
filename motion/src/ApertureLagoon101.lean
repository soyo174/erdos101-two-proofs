import ApertureHedge101
/- Uniformizing polynomial sublevel estimates on bounded records. The coefficient sequence is free to depend on the entire test configuration. -/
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

theorem assemble (cp:Supremum K) (d:Nat) (l:Nat→List K)
    (h:∀n,(l n).length=d) (q:free.p (fun n=>∀x∈l n,Box R x)):
    ∃r:List K,r.length=d ∧ Aligned l r:=by
  induction d generalizing l with
  | zero=>
    have e:l=fun _=>[]:=funext fun n=>List.length_eq_zero_iff.mp (h n)
    rw [e]
    exact ⟨[],rfl,.nil⟩
  | succ d ih=>
    have f (n:Nat):l n≠[]:=by have:=h n;intro p;rw [p] at this;simp at this
    let a:=fun n=>(l n).head (f n)
    let w:=fun n=>(l n).tail
    have e (n:Nat):l n=a n::w n:=(List.cons_head_tail (f n)).symm
    have t:=reads cp (X:=a) (R:=R) (free.more q (fun n b=>b _ (by rw [e];simp)))
    obtain ⟨r,u,v⟩:=ih w (fun n=>by simp [w,h])
      (free.more q (fun n b _ i=>b _ (by rw [e];exact List.mem_cons_of_mem _ i)))
    refine ⟨read a::r,by simp [u],?_⟩
    have eq:l=fun n=>a n::w n:=funext e
    rw [eq]
    exact .cons t v

theorem chilled (cp:Supremum K) (R:K) {P:Nat→ChartCoef K}
    (b:∀n,presented (ilist m k) (P n)):
    ∃F:ChartCoef K,(∃i∈ilist m k,F i≠0) ∧
      ∀ε:K,0<ε→free.p (fun n=>∀l:List K,l.length=k→(∀x∈l,Box R x)→
        Box (tiny K n) (script m (P n) l)→Box ε (script m F l)):=by
  obtain ⟨F,p,t⟩:=polish_limit (A:=free) (F:=P) cp (free.all b)
  refine ⟨F,p,?_⟩
  intro ε ep
  apply Classical.byContradiction
  intro no
  have g:= (free.side _).resolve_left no
  let bad:=fun n (l:List K)=>l.length=k ∧ (∀x∈l,Box R x) ∧ Box (tiny K n) (script m (P n) l) ∧
    ¬Box ε (script m F l)
  have sample (n:Nat):∃l:List K,l.length=k ∧ ((∃w,bad n w)→bad n l):=by
    by_cases f:∃w,bad n w
    · obtain ⟨w,m⟩:=f
      exact ⟨w,m.1,fun _=>m⟩
    exact ⟨List.replicate k 0,by simp,fun h=>False.elim (f h)⟩
  let L:=fun n=>(sample n).choose
  have h:free.p (fun n=>bad n (L n)):=by
    apply free.more g
    intro n a
    apply (sample n).choose_spec.2
    apply Classical.byContradiction
    intro e
    apply a
    exact fun l v w x=>Classical.byContradiction (fun y=>e ⟨l,v,w,x,y⟩)
  obtain ⟨r,rk,s⟩:=assemble cp k L (fun n=>(sample n).choose_spec.1)
    (free.more h (fun _ c=>c.2.1))
  have u:=s.scripted (G:=P) (F:=F) (n:=m) (fun i q=>t i (by rwa [rk] at q))
  have z:Follows free (fun n=>script m (P n) (L n)) 0:=by
    intro δ dp
    obtain ⟨N,d⟩:=tiny_after cp dp
    apply free.more (free.both h (free.tails (show Tail (fun n=>N≤n) from ⟨N,fun _ h=>h⟩)))
    intro n j
    rw [show ∀x:K,x-0=x by intro;grind]
    exact j.1.2.2.1.widen (Std.le_of_lt (d _ j.2))
  have j:=s.scripted (G:=fun _=>F) (F:=F) (n:=m) (fun _ _=>Follows.fixed free _)
  rw [same_limit u z rfl] at j
  apply free.no
  apply free.more (free.both h (j ε ep))
  intro n k
  apply k.1.2.2.2
  simpa only [show ∀x:K,x-0=x by intro;grind] using! k.2

end Slurry
end Ridge
end
end Aperture101.Motion
