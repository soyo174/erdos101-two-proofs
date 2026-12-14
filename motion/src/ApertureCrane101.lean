import ApertureTruss101
/- Symmetric products of scalar lifts are quadratic lifts. -/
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

namespace Panels
open Array101.Harp (Key Scalar)
open Array101.Quill (Quadric)

section pure
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {g f:V→K} {L₄:List (V→K)}

theorem xcol : Scalar t X X:=
  ⟨fun _=>1,fun _=>0,by intro e h i;dsimp only;grind⟩

theorem anycol (a:K) : Scalar t X (fun _=>a):=
  ⟨fun _=>0,fun _=>a,by intro e h i;dsimp only;grind⟩

theorem times (m:Scalar t X g) (n:Scalar t X f):
    Quadric t X (fun p=>g p*f p):=by
  obtain ⟨a,b,h⟩:=m
  obtain ⟨c,d,l⟩:=n
  refine ⟨fun e=>(a e*c e,a e*d e+b e*c e,b e*d e),?_⟩
  intro e u i
  dsimp only
  rw [h e u i,l e u i]
  unfold Array101.Quill.eval
  dsimp only;grind

theorem plus_col (m:Scalar t X g) (n:Scalar t X f) (c:K):
    Scalar t X (fun p=>g p+c*f p):=by
  obtain ⟨a,b,h⟩:=m
  obtain ⟨j,d,l⟩:=n
  refine ⟨fun e=>a e+c*j e,fun e=>b e+c*d e,?_⟩
  intro e u i
  dsimp only
  rw [h e u i,l e u i];grind

def atPoint (l:List (V→K)) (p:V):List K:=l.map (· p)

theorem mix_col (w:List K) (h:∀f∈L₄, Scalar t X f):
    Scalar t X (fun p=>mix w (atPoint L₄ p)):=by
  induction L₄ generalizing w with
  | nil=>simpa only [atPoint,List.map_nil,mix] using (anycol (t:=t) (X:=X) 0)
  | cons g l ih=>
    cases w with
    | nil=>simpa only [mix] using (anycol (t:=t) (X:=X) 0)
    | cons a w=>
      have u:=plus_col (ih w (fun f i=>h f (by simp [i]))) (h g (by simp)) a
      have m:(fun p=>mix (a::w) (atPoint (g::l) p))=(fun p=>mix w (atPoint l p)+a*g p):=by
        funext p;unfold atPoint;rw [List.map_cons,mix];grind
      exact m.symm ▸ u

def tile (l:List (V→K)) (w:List K) (p:V):K:=mix w (walls (atPoint l p))

theorem tiled (w:List K) (h:∀f∈L₄,Scalar t X f):Quadric t X (tile L₄ w):=by
  induction L₄ generalizing w with
  | nil=>
    exact Array101.Quill.scalar_quad (anycol (mix w (walls [])))
  | cons g l ih=>
    have j:=h g (by simp)
    have r:=ih (w.tail.tail.drop l.length) (fun f i=>h f (by simp [i]))
    have q:=r.plus (times j (mix_col w.tail.tail (fun f i=>h f (List.mem_cons_of_mem _ i)))) 1
    have b:= (q.plus (times j j) (w.tail.headD 0)).plus (Array101.Quill.scalar_quad j) (w.headD 0)
    refine Eq.mpr (congrArg (Quadric t X) ?_) b
    funext p
    unfold tile atPoint
    rw [List.map_cons,mix_step,List.length_map]
    grind
variable {L₅:List ((ι→K)→K)}

theorem tint_mix (w:List K) (h:∀f∈L₅,Tint 2 f):
    Tint 2 (fun p=>mix w (atPoint L₅ p)):=by
  induction L₅ generalizing w with
  | nil=>simpa only [atPoint,List.map_nil,mix] using (Tint.lit (n:=2) (ι:=ι) (0:K))
  | cons g l ih=>
    cases w with
    | nil=>simpa only [mix] using (Tint.lit (n:=2) (ι:=ι) (0:K))
    | cons a w=>
      simp only [atPoint,List.map_cons,mix]
      exact ((h g (by simp)).scale a).sum (ih w (fun f i=>h f (by simp [i])))

theorem tint_tile (w:List K) (h:∀f∈L₅,Tint 2 f):
    Tint 4 (tile L₅ w):=by
  induction L₅ generalizing w with
  | nil=>exact Tint.lit (mix w (walls []))
  | cons g l ih=>
    have j:=h g (by simp)
    have r:=ih (w.tail.tail.drop l.length) (fun f i=>h f (by simp [i]))
    have q:=j.mul (tint_mix (L₅:=l) w.tail.tail (fun f i=>h f (List.mem_cons_of_mem _ i)))
    have b:=(((j.raise (show 2≤4 by decide)).scale (w.headD 0)).sum
      ((j.mul j).scale (w.tail.headD 0))).sum q
    refine Eq.mpr (congrArg (Tint 4) ?_) (b.sum r)
    funext p
    unfold tile atPoint
    rw [List.map_cons,mix_step,List.length_map]

end pure
end Panels
end Slurry
end Ridge
end
end Aperture101.Motion
