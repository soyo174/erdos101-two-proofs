import ApertureGlimmer101
/- Freezing normalized small-value energy on arbitrarily chosen dense subarrays. -/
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
variable {P:Nat→ChartCoef K}
def Subzero (A:Album V K) (E:Nat→List (Quad V)) (k m:Nat) (P:Nat→ChartCoef K):Prop:=
  ∀n,presented (ilist m 7) (P n) ∧ ∀e∈E n,Box (tiny K n) (script m (P n) (tuple k (A.x n) (A.w n) (A.z n) e))

theorem Mist.extract_core (h:Mist A R J H ε) (r:Tests V K) (rp:1≤R)
    (sub:∀n,(E n).Sublist (A.t n)) (b:Subzero A E k m P) {a:ExpKey} (p:a∈ilist m 3)
    (f:∀i∈ilist m 4,Follows free (fun n=>P n (a++i)) (F i)):
    Fog free E A.pay (fun e=>script m F (A.base4 e)≠0):=by
  have w (j:Nat):Fog free E A.pay
      (fun e=>¬Box (tiny K j+tiny K j) (script m F (A.base4 e))):=by
    intro q _
    obtain ⟨N,_,η,ρ,hη,hρ,hb⟩:=close_polynomial r.law r.cg r.bar r.cp R q k m rp _ (tiny_pos K j)
    obtain ⟨M,hM⟩:=tiny_after r.cp hη
    obtain ⟨L,hL⟩:=tiny_after r.cp hρ
    refine ⟨fun n=>above m (tiny K j) (P n) (A.w n) (A.z n),free.tails ⟨N+M+L,?_⟩,?_⟩
    · intro n d
      have u:∀x∈A.s n,Box R (A.u n x):=by
        intro x e
        have a:=(h.small n x e).1
        unfold Box at *;grind
      exact Nat.le_of_lt (hb ((h.raw n).restrict (sub n)) (Nat.le_trans (show N≤n by omega) (Nat.le_of_lt (h.big n)))
        (fun e m=>h.pos n e ((sub n).subset m)) (fun e m=>h.vel n e ((sub n).subset m)) u
        (fun e m=>(h.rate n |>.widen (Std.le_of_lt (hM n (by omega)))) e ((sub n).subset m)) (P n) (b n).1.1
        (fun e m=>((b n).2 e m).widen (Std.le_of_lt (hL n (by omega)))))
    intro e t d
    have y:=(h.ray4 r.cp (Seen.down sub t)).scripted (n:=m) (G:=fun n i=>P n (a++i)) (F:=F) f
    apply free.more (y _ (tiny_pos K j))
    intro n v
    refine ⟨a,p,?_⟩
    have k:=rad_box (script m (fun i=>P n (a++i))
      [(A.z n (e n)).1,(A.z n (e n)).2,(A.w n (e n)).1,(A.w n (e n)).2]) (tiny K j)
    unfold Box at d v k
    grind only
  exact (Fog.sequence w).mono (fun _ _ v=>not_tiny r.cp _ v)

theorem Mist.operate (h:Mist A R J H ε) (r:Tests V K) (rp:1≤R)
    (jp:0<J) (un:∀{T:K→Prop},Library T→Fog free A.t A.pay
      (fun e=>∃M:Motor K,(∀x∈M.script8,T x) ∧ Pinned M (A.hit .A e)))
    (g:Thick A E) (b:Subzero A E k m P):False:=by
  obtain ⟨f,⟨i,t,ne⟩,u⟩:=polish_limit (A:=free) (F:=P) (o:=ilist m 7) r.cp
    (free.all (fun n=>(b n).1))
  obtain ⟨a,p,c,v,rfl⟩:=dim_cut t
  have d:=h.extract_core r rp g.1 b (F:=fun j=>f (a++j)) p (fun j q=>u _ (dim_join p q))
  obtain ⟨D,p,za⟩:=g.2
  obtain ⟨e,b,u,h₀⟩:=d.crop p (fun _=>List.Sublist.refl _) za
  have y:Thick A e:=⟨fun n=>(b n).trans (g.1 n),2*D,by omega,u⟩
  exact h.escape r rp jp un y (n:=m) (F:=fun j=>f (a++j)) ⟨c,v,ne⟩
    (fun e m=>Classical.byContradiction (h₀ e m))

end Ridge
end
end Aperture101.Motion
