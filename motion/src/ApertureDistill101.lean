import ApertureMosaic101
/- Every bounded transverse stack of approximate scalar lifts has diffuse joint center coordinates. Append one near-compatible motion, with all constants uniform over arrays. -/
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

variable {Z:V→Fin (q₀+1+1+1)→K} {σ τ:Quad V→Fin (q₀+1+1+1)→K}

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Framelet.drop (g:Framelet s t X Y Z σ τ H R ε δ):
    Framelet s t X Y (rest Z) (rest σ) (rest τ) H R ε δ:=by
  have f:=g.steps
  rw [Rungs] at f
  exact ⟨fun i=>g.scale i.succ,⟨fun i _=>g.cells.lines i.succ (List.mem_finRange _),
    fun i _=>g.cells.sizes i.succ (List.mem_finRange _)⟩,f.1⟩

theorem Framelet.plumb (g:Framelet s t X Y Z σ τ H R ε δ):
    Near t X (fun _=>0) (first Z) W (front σ τ) δ ∧
    (∀i∈s,Box 1 (0:K) ∧ Box 1 (first Z i)) ∧ bounded t (front σ τ) R ∧
    Remote s X Y (fun _=>0) (first Z) (fun p=>tones (rest Z p)) H ε:=by
  have f:=g.steps
  rw [Rungs] at f
  refine ⟨?_,?_,g.cells.sizes (Fin.succ (Fin.succ 0)) (List.mem_finRange _),f.2⟩
  · intro e he i
    have a:=g.cells.lines (Fin.succ (Fin.succ 0)) (List.mem_finRange _) e he i
    change Box δ (first Z (name i e)-((front σ τ e).1*X (name i e)+(front σ τ e).2)) at a
    rw [show (W e).1*0=0 by grind,show first Z (name i e)-0=first Z (name i e) by grind]
    exact a
  · exact fun p m=>⟨by unfold Box;grind,(rad_box _ _).mp (g.scale _ p m)⟩

theorem all_angles (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (ep:0<ε) (H q k:Nat):
  ∀{D m:Nat} {F:ChartCoef K},0<D→(∃i∈ilist m (5+2*q),F i≠0)→
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
        {Y:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t x y W R→Strong s t J→Height s t x y W→bounded t W R→
      Framelet s t x y Y σ τ H R ε δ→
      D*count t (fun e=>Box δ (script m F (long5 k x W σ τ e)))<s.length^2:=by
  induction q generalizing k with
  | zero=>
    intro D m F dp u
    obtain ⟨N,np,δ,w,h⟩:=five law cg bar cp (show 0≤R by grind) jp dp k u
    refine ⟨N,np,δ,w,?_⟩
    intro s t X Y W Z σ τ n r a z _ _
    change D*count t (fun e=>Box δ (script m F (row5 k X W e ++ [])))<s.length^2
    simpa using h n r a z
  | succ q ih=>
    intro D m F dp u
    obtain ⟨G,p,v⟩:=rearrange (q₀:=q) u
    have prev:Preview V R J H ε q:=ih 0
    obtain ⟨N,np,δ,w,h⟩:=advance_exact law cg bar cp rp jp dp ep k (Weft.grade q m) q prev p
    refine ⟨N,np,δ,w,?_⟩
    intro s t X Y W Z σ τ n r a z b g
    obtain ⟨e₁,e₂,e₃,e₄⟩:=g.plumb (W:=W)
    apply Nat.lt_of_le_of_lt _ (h n r a z e₁ e₂ b e₃ g.drop e₄)
    apply Nat.mul_le_mul_left
    apply count_mono
    intro e _ h₀
    have hx:=v (Weft.pack k X W (front σ τ) (rest σ) (rest τ) e)
    rw [Weft.pack_book,tail_axes] at hx
    rwa [hx]

theorem preview (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (ep:0<ε) (H q:Nat):Preview V R J H ε q:=
  all_angles law cg bar cp rp jp ep H q 0

theorem spray (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:1≤R) (jp:0<J) (dp:0<D) (ep:0<ε) (H k m q:Nat):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧ ∀{s:List V} {t:List (Quad V)} {X Y U V₀:V→K} {W W₀:Quad V→K×K}
      {Z:V→Fin (q+1+1)→K} {σ τ:Quad V→Fin (q+1+1)→K},
      N≤s.length→Raw s t X Y W R→Strong s t J→Height s t X Y W→Near t X U V₀ W W₀ δ→
      (∀i∈s,Box 1 (U i) ∧ Box 1 (V₀ i))→bounded t W R→bounded t W₀ R→
      Framelet s t X Y Z σ τ H R ε δ→
      Remote s X Y U V₀ (fun p=>tones (Z p)) H ε→∀F:ChartCoef K,presented (ilist m (7+2*q)) F→
      D*count t (fun e=>Box δ (script m F (long7 k X W W₀ σ τ e)))<s.length^2:=by
  exact advance law cg bar cp rp jp dp ep k m q (preview law cg bar cp rp jp ep H q)

end Slurry
end Ridge
end
end Aperture101.Motion
