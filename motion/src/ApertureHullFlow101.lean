import ApertureHullStep101
/- Uniform mixed correction via a scalar supremum; no matrix, rank semicontinuity or inverse function theorem. -/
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


namespace Hull
open Compression (Mode Fits reset scale fits_linear)
open Array101.Harp (Scalar)
variable {p:V} {r h:Mode V K} {X' Y' Z Z':V→K} {W':Quad V→K×K}
  {c₀:K} {e:Quad V} {C₀ D₀:Nat→K}


variable {XX YY ZZ:Nat→V→K} {WW:Nat→Quad V→K×K} {rr:Nat→Mode V K}

variable {θ:K}

def Attempt (s:List V) (t:List (Quad V)) (X X' Y':V→K) (r:Mode V K)
    (δ θ c:K):Prop:=
  ∃h Z,Rep t X X' Y' h Z ∧ Size s (reset r h 1) c ∧
    ∀i∈s,Box ((1-c)*θ) (δ*Z i)

theorem pos_inv (u:0<a):0<a⁻¹:=by
  apply Classical.byContradiction;intro no
  have:=OrderedRing.mul_nonneg (show 0≤ -a⁻¹ by grind) (show 0≤a by grind)
  have:=Field.inv_mul_cancel (by grind:a≠0)
  grind

theorem halve (K:Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [OrderedRing K]:∃θ:K,0<θ ∧ θ+θ=1:=by
  refine ⟨(2:K)⁻¹,pos_inv (by grind),?_⟩
  have:=Field.inv_mul_cancel (by grind:(2:K)≠0)
  grind

theorem bound (d:0≤c) (b:Box a x):Box (c*a) (c*x):=by
  have:=OrderedRing.mul_nonneg d (show 0≤x+a by unfold Box at *;grind)
  have:=OrderedRing.mul_nonneg d (show 0≤a-x by unfold Box at *;grind)
  unfold Box
  grind

theorem unit (d:0<c) (b:Box c x):Box 1 (c⁻¹*x):=by
  have:=bound (show 0≤c⁻¹ by have:=pos_inv d;grind) b
  rwa [Field.inv_mul_cancel (by grind:c≠0)] at this

theorem budget (d:0≤c) (k:θ+θ=1)
    (f:Box ((1-c)*θ) (δ*x)) (p:Box (θ*θ) (δ*y)):
    Box ((1-c*θ)*θ) (δ*(x+c*y)):=by
  have a:=bound d p
  have b:(1-c*θ)*θ=(1-c)*θ+c*(θ*θ):=by grind only
  rw [b]
  unfold Box at *
  grind

theorem shrink (d:0<c) (f:Box θ (c⁻¹*(a-1*b)-1*x)):
    Box (c*θ) (a-1*(b- -c*x)):=by
  have:=bound (show 0≤c by grind) f
  have z:=Field.inv_mul_cancel (by grind:c≠0)
  rw [show a-1*(b- -c*x)=c*(c⁻¹*(a-1*b)-1*x) by grind only]
  exact this

theorem attempt_zero (b:Size s r 1) (t:List (Quad V)) (X X' Y':V→K) (δ θ:K):
    Attempt s t X X' Y' r δ θ 1:=by
  refine ⟨_,_,Rep.nil t X X' Y',?_,?_⟩
  · intro i m;have:=b i m
    simp only [reset];unfold Box at *;grind
  intro i _;unfold Box;grind

theorem advance (g:Net.Shines t X' Y' W') (k:θ+θ=1) (w:Retry s t X X' Y' W' δ θ)
    (p:Fits t X W' r) (d:0<c) (a:Attempt s t X X' Y' r δ θ c):
    Attempt s t X X' Y' r δ θ (c*θ):=by
  obtain ⟨h,Z,q,b,z⟩:=a
  have l:=fits_linear t X W'
  have m:=l.scale_ok (l.reset_ok p (q.mixed g) 1) c⁻¹
  obtain ⟨j,Z',v,f,r'⟩:=w _ m (fun i k=>⟨unit d (b i k).1,unit d (b i k).2⟩)
  refine ⟨_,_,q.combo v c,?_,fun i m=>budget (by grind:0≤c) k (z i m) (r' i m)⟩
  intro i e
  exact ⟨shrink d (f i e).1,shrink d (f i e).2⟩

theorem squeeze (cp:Supremum K) (q:K→Prop) (k:θ+θ=1) (l:0<θ) (z:q 1)
    (step:∀c,0<c→q c→q (c*θ)) (d:0<ε):∃c,0≤c ∧ c≤ε ∧ q c:=by
  let P:=fun b:K=>0≤ -b ∧ q (-b)
  obtain ⟨a,up,lo⟩:=cp P ⟨-1,by unfold P;rw [show - -(1:K)=1 by grind];exact ⟨by grind,z⟩⟩
    ⟨0,by intro b h;have:=h.1;grind⟩
  apply Classical.byContradiction
  intro no
  have m:∀b,P b→ -b>ε:=by
    intro b h;apply Classical.byContradiction
    intro u;exact no ⟨-b,h.1,by grind,h.2⟩
  have u:=lo (-ε) (fun b h=>by have:=m b h;grind)
  have f:=lo (a+a) (by
    intro b h
    have d₀:0< -b:=by have:=m b h;grind
    have g:=step _ d₀ h.2
    have y:0< -b*θ:=OrderedRing.mul_pos d₀ l
    have v:=up (-(-b*θ)) (by
      unfold P
      rw [show - -(-b*θ)= -b*θ by grind];exact ⟨by grind,g⟩)
    have r:b*θ+b*θ=b:=by grind only
    grind)
  grind

end Hull
end Ridge
end
end Aperture101.Motion
