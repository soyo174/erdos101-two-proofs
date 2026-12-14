import ApertureWaffle101
import RippleChord101
/- Distinguish pure vertical poles from controlled clocks by finite elimination. -/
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

namespace Compression
open Burst (mag_nonneg mag_mul)
open Array101.Reed (product)
open Array101.Wave (rad_add)
open Array101.Ripple (Soft)
variable {p:V} {F₀ G₀:List V} {U₀ V₀:V→K} {W₀:Quad V→K×K}

structure Mode (V K:Type) where
  u:V→K
  v:V→K

variable {P:Mode V K→Prop} {r h:Mode V K}

def reset (r h:Mode V K) (a:K):Mode V K:=
  ⟨fun p=>r.u p-a*h.u p,fun p=>r.v p-a*h.v p⟩
def scale (r:Mode V K) (a:K):Mode V K:=
  ⟨fun p=>a*r.u p,fun p=>a*r.v p⟩

structure LinearFamily (P:Mode V K→Prop):Prop where
  reset_ok:∀{r h},P r→P h→∀a:K,P (reset r h a)
  scale_ok:∀{r},P r→∀a:K,P (scale r a)

def Fixed (P:Mode V K→Prop) (p:V) (r:Mode V K):=P r ∧ r.v p=0
def Ground (P:Mode V K→Prop) (p:V) (r:Mode V K):=P r ∧ r.u p=0
def Quiet (s:List V) (r:Mode V K):=∀i∈s,r.u i=0
def Small (s:List V) (r:Mode V K) (a:K):=∀i∈s,rad (r.u i)≤a

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem LinearFamily.ground (b:LinearFamily P) (p:V):LinearFamily (Ground P p):=by
  constructor
  · rintro r h ⟨x,e⟩ ⟨y,f⟩ a
    exact ⟨b.reset_ok x y a,by simp only [reset,e,f];grind⟩
  · rintro r ⟨x,e⟩ a
    exact ⟨b.scale_ok x a,by simp only [scale,e];grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem LinearFamily.fixed (b:LinearFamily P) (p:V):LinearFamily (Fixed P p):=by
  constructor
  · rintro r h ⟨x,e⟩ ⟨y,f⟩ a
    exact ⟨b.reset_ok x y a,by simp only [reset,e,f];grind⟩
  · rintro r ⟨x,e⟩ a
    exact ⟨b.scale_ok x a,by simp only [scale,e];grind⟩

theorem rad_sub (a b:K):rad (a-b)≤rad a+rad b:=by
  unfold rad
  split <;> split <;> split <;> grind

theorem budget (s:List V) (r:Mode V K):∃M:K,0<M ∧ Small s r M:=by
  induction s with
  | nil=>exact ⟨1,by grind,by simp [Small]⟩
  | cons p l ih=>
    obtain ⟨M,k,q⟩:=ih
    have z:=mag_nonneg (r.u p)
    refine ⟨M+rad (r.u p),by grind,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|v
    · grind
    have:=q i v
    grind

theorem stabilize (b:LinearFamily P) (s:List V) (p:V)
    (q:∀r,P r→Quiet s r→r.v p=0):
    ∃C:K,0<C ∧ ∀r,P r→∀a:K,0≤a→Small s r a→rad (r.v p)≤C*a:=by
  induction s generalizing P with
  | nil=>
    refine ⟨1,by grind,?_⟩
    intro r h a pa _
    rw [q r h (by simp [Quiet])]
    unfold rad
    grind
  | cons i l ih=>
    have h:∀r,Ground P i r→Quiet l r→r.v p=0:=by
      rintro r ⟨m,z⟩ g
      apply q r m
      intro u v
      rcases List.mem_cons.mp v with e|e
      · rwa [e]
      exact g u e
    obtain ⟨C,d,f⟩:=ih (b.ground i) h
    by_cases w:∃h,P h ∧ h.u i≠0
    · obtain ⟨j,jp,ne⟩:=w
      let k:=scale j (j.u i)⁻¹
      have k₁:P k:=b.scale_ok jp _
      have k₂:k.u i=1:=Field.inv_mul_cancel ne
      obtain ⟨M,g,t⟩:=budget l k
      have m:=mag_nonneg (k.v p)
      have pos:=OrderedRing.mul_pos d (show 0<1+M by grind)
      refine ⟨C*(1+M)+rad (k.v p),by grind,?_⟩
      intro r r₁ a a₁ r₂
      let u:=reset r k (r.u i)
      have hh:Ground P i u:=⟨b.reset_ok r₁ k₁ _,by simp only [u,reset,k₂];grind⟩
      have y:=r₂ i (by simp)
      have d₁:Small l u (a+a*M):=by
        intro j v
        have z:=rad_sub (r.u j) (r.u i*k.u j)
        have zz:=product y (t j v)
        have s:=r₂ j (List.mem_cons_of_mem i v)
        change rad (r.u j-r.u i*k.u j)≤_
        grind
      have aa:=OrderedRing.mul_nonneg a₁ (Std.le_of_lt g)
      have t₁:=f u hh _ (by grind) d₁
      have t₂:=product y (Std.le_refl (rad (k.v p)))
      have t₃:=rad_add (u.v p) (r.u i*k.v p)
      rw [show u.v p+r.u i*k.v p=r.v p by simp only [u,reset];grind] at t₃
      rw [show (C*(1+M)+rad (k.v p))*a=C*(a+a*M)+a*rad (k.v p) by grind]
      grind only
    refine ⟨C,d,?_⟩
    intro r r₁ a a₁ r₂
    exact f r ⟨r₁,Classical.byContradiction (fun x=>w ⟨r,r₁,x⟩)⟩ a a₁
      (fun j v=>r₂ j (List.mem_cons_of_mem i v))
end Compression
end Ridge
end
end Aperture101.Motion
