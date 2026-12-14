import ApertureLagoon101
/- A uniformly conditioned family of approximate scalar columns is jointly diffuse: no exact lifts, span, or extra motion required. -/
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

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem long_bounded (q:Raw s t X Y W R) (g:bounded t W R)
    (f:Family t X (List.finRange (q₀+1+1)) Y₁ σ₁ τ₁ R δ)
    (h:e₁∈t) (k:Nat):
    (long5 k X W σ₁ τ₁ e₁).length=5+2*q₀ ∧ ∀x∈long5 k X W σ₁ τ₁ e₁,Box R x:=by
  refine ⟨by simp [long5,row5,Atrium.keys_len,outlines_len];omega,?_⟩
  intro x e
  rcases List.mem_append.mp e with a|b
  · simp only [row5,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl
    · exact q.bx _ (Array101.Meadow.seen q h _)
    · exact q.bx _ (Array101.Meadow.seen q h _)
    · exact q.bx _ (Array101.Meadow.seen q h _)
    · exact (g _ h).1
    exact (g _ h).2
  obtain ⟨p,m,v⟩:=List.mem_flatMap.mp (List.mem_reverse.mp b)
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp m
  obtain ⟨a,b₁⟩:=f.sizes i.succ (List.mem_finRange _) _ h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl
  · exact a
  exact b₁

def Across (V:Type) (J D k q m N:Nat) (R C δ:K) (F:ChartCoef K):Prop:=
  ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
    {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
    N≤s.length→Raw s t x y W R→Strong s t J→Height s t x y W→bounded t W R→
    (∀i,∀p∈s,rad (Z p i)≤1)→Family t x (List.finRange (q+1+1)) Z σ τ R δ→
    Locked s x y Z C→D*count t (fun e=>Box δ (script m F (long5 k x W σ τ e)))<s.length^2

theorem orbit (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (cl:1≤C) (k m q:Nat):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀F:ChartCoef K,presented (ilist m (5+2*q)) F→
      Across V J D k q m N R C δ F:=by
  obtain ⟨M,_,η,g,u⟩:=erect law cg bar cp rp jp cl
  apply Classical.byContradiction
  intro no
  have ex (n:Nat):∃F:ChartCoef K,presented (ilist m (5+2*q)) F ∧
      ¬Across V J D k q m (n+1) R C (tiny K n) F:=by
    apply Classical.byContradiction
    intro f
    apply no
    refine ⟨n+1,by omega,_,tiny_pos K n,?_⟩
    intro F e
    apply Classical.byContradiction
    exact fun a=>f ⟨F,e,a⟩
  let G:=fun n=>(ex n).choose
  obtain ⟨F,p,r⟩:=chilled (P:=G) cp R (fun n=>(ex n).choose_spec.1)
  obtain ⟨N,_,ε,e,v⟩:=all_angles law cg bar cp rp jp g (4*J) q k dp p
  obtain ⟨L,l⟩:=tiny_after cp e
  obtain ⟨H,h⟩:=tiny_after cp g
  obtain ⟨i,c,d⟩:=free.exists_at (free.both (r ε e)
    (free.tails (show Tail (fun i=>M+N+L+H≤i) from ⟨_,fun _ b=>b⟩)))
  apply (ex i).choose_spec.2
  intro s t x y W Z σ τ n a j b z f y₁ y₂
  have e₀:=u (by omega) a j b (Nat.le_refl _) (Std.le_refl _)
    (y₁.widen (Std.le_of_lt (h i (by omega)))) y₂
  have t₀:Framelet s t x y Z σ τ (4*J) R η ε:=
    ⟨f,y₁.widen (Std.le_of_lt (l i (by omega))),e₀⟩
  apply Nat.lt_of_le_of_lt _ (v (by omega) a j b z t₀)
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e₁ he h₁
  obtain ⟨len,sz⟩:=long_bounded a z y₁ he k
  exact c _ len sz h₁

end Slurry
end Ridge
end
end Aperture101.Motion
