import ApertureMarble101
/- No nontrivial moving polynomial in all center parameters and three selected angles. -/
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
variable {G₀:Nat→ChartCoef K}
def Veil (A:Album V K) (P:Prism V K q₀) (E:Nat→List (Quad V)) (k m:Nat) (G₀:Nat→ChartCoef K):Prop:=
  ∀n,presented (ilist m (7+2*q₀)) (G₀ n) ∧ ∀e∈E n,Box (tiny K n) (script m (G₀ n) (long7 k (A.x n) (A.w n) (A.z n) (P.σ n) (P.τ n) e))

theorem Plate.extract_core (h:Plate A P R J H ε) (r:Tests V K) (rp:1≤R)
    (sub:∀n,(E n).Sublist (A.t n)) (b:Veil A P E k m G₀) {a:ExpKey} (p:a∈ilist m 3)
    (f:∀i∈ilist m (4+2*q₀),Follows free (fun n=>G₀ n (a++i)) (F i)):
    Fog free E A.pay (fun e=>script m F (P.face4 A e)≠0):=by
  have w (j:Nat):Fog free E A.pay
      (fun e=>¬Box (tiny K j+tiny K j) (script m F (P.face4 A e))):=by
    intro q qp
    obtain ⟨N,_,η,ρ,hη,hρ,hb⟩:=marble r.law r.cg r.bar r.cp R q k m q₀ rp qp _ (tiny_pos K j)
    obtain ⟨M,hM⟩:=tiny_after r.cp hη
    obtain ⟨L,hL⟩:=tiny_after r.cp hρ
    refine ⟨fun n=>pulse7 m (tiny K j) (G₀ n) (A.w n) (A.z n) (P.σ n) (P.τ n),free.tails ⟨N+M+L,?_⟩,?_⟩
    · intro n d
      have u:∀x∈A.s n,Box R (A.u n x):=by
        intro x e
        have a:=(h.cloud.small n x e).1
        unfold Box at *;grind
      exact Nat.le_of_lt (hb ((h.cloud.raw n).restrict (sub n)) (Nat.le_trans (show N≤n by omega) (Nat.le_of_lt (h.cloud.big n)))
        (fun e m=>h.cloud.pos n e ((sub n).subset m)) (fun e m=>h.cloud.vel n e ((sub n).subset m)) u
        (fun e m=>(h.cloud.rate n |>.widen (Std.le_of_lt (hM n (by omega)))) e ((sub n).subset m))
        ((h.ready n).lines.shorten (sub n).subset (fun _ z=>z)) (G₀ n) (b n).1.1
        (fun e m=>((b n).2 e m).widen (Std.le_of_lt (hL n (by omega)))))
    intro e t d
    have y:=((h.cloud.ray4 r.cp (Seen.down sub t)).append (h.path r.cp (Seen.down sub t))).scripted (n:=m) (G:=fun n i=>G₀ n (a++i)) (F:=F)
      (fun i j=>f i (by simpa only [List.length_append,List.length_reverse,keys_len,Prism.rows_len,
        Album.base4,List.length_cons,List.length_nil] using j))
    apply free.more (y _ (tiny_pos K j))
    intro n v
    refine ⟨a,p,?_⟩
    unfold Prism.face4 at d
    change Box _ (script m (fun i=>G₀ n (a++i)) (_++_)-_) at v
    rw [script_fuse] at v
    have k:=rad_box (script m (Atrium.bind m (fun i=>G₀ n (a++i))
      (outside (P.σ n) (P.τ n) (e n)))
      [(A.z n (e n)).1,(A.z n (e n)).2,(A.w n (e n)).1,(A.w n (e n)).2]) (tiny K j)
    have eq:(fun i=>Atrium.bind m (G₀ n) (outside (P.σ n) (P.τ n) (e n)) (a++i))=
        Atrium.bind m (fun i=>G₀ n (a++i)) (outside (P.σ n) (P.τ n) (e n)):=by
      funext i;simp [Atrium.bind]
    rw [eq]
    unfold outside at k ⊢
    unfold Box at d v k
    grind only
  exact (Fog.sequence w).mono (fun _ _ v=>not_tiny r.cp _ v)

theorem Plate.operate (h:Plate A P R J H ε) (r:Tests V K) (rp:1≤R)
    (jp:0<J) (ep:0<ε)
    (g:Thick A E) (b:Veil A P E k m G₀):False:=by
  obtain ⟨f,⟨i,t,ne⟩,u⟩:=polish_limit (A:=free) (F:=G₀) (o:=ilist m (7+2*q₀)) r.cp
    (free.all (fun n=>(b n).1))
  obtain ⟨a,p,c,v,rfl⟩:=break_keys (n:=m) (u₁:=i) (m:=3) (k:=4+2*q₀)
    (by rwa [show 3+(4+2*q₀)=7+2*q₀ by omega])
  have d:=h.extract_core r rp g.1 b (F:=fun j=>f (a++j)) p (fun j q=>u _ (by rw [show 7+2*q₀=3+(4+2*q₀) by omega];exact link_keys p q))
  obtain ⟨D,p,za⟩:=g.2
  obtain ⟨e,b,u,h₀⟩:=d.crop p (fun _=>List.Sublist.refl _) za
  have y:Thick A e:=⟨fun n=>(b n).trans (g.1 n),2*D,by omega,u⟩
  exact h.escape r rp jp ep y (n:=m) (F:=fun j=>f (a++j)) ⟨c,v,ne⟩
    (fun e m=>Classical.byContradiction (h₀ e m))

end Ridge
end
end Aperture101.Motion
