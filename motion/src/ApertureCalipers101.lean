import ApertureCabin101
/- Uniform row test for cubic horizontal motions; no compactness or angle cutoff inside the lemma. -/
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

variable {P:Mode V K→Prop} {r h:Mode V K}


open Slurry (mix load collapse)
variable {F₁:List (Mode V K)} {l₀:Sheet V K}

def NearQuad (X U:V→K) (e:Quad V) (δ:K) : Prop:=
  ∃a b c:K,∀i:Role,let j:=name i e;Box δ (U j-(a*X j*X j+b*X j+c))

theorem divisor (u:Box ε x) (v:Box ε y) (p:1≤z) (q:x-y=z*w) :
    Box (2*ε) w:=by
  unfold Box at *
  constructor
  · apply Classical.byContradiction;intro k
    have t:=OrderedRing.mul_nonneg (show 0≤z-1 by grind) (show 0≤ -w by grind)
    grind
  apply Classical.byContradiction;intro k
  have t:=OrderedRing.mul_nonneg (show 0≤z-1 by grind) (show 0≤w by grind)
  grind

def polynomial (a b c d x:K):=a*x*x*x+b*x*x+c*x+d

theorem divide (p:Box ε (polynomial a b c d x))
    (q:Box ε (polynomial a b c d y)) (h:x+1≤y):
    Box (2*ε) (a*(x*x+x*y+y*y)+b*(x+y)+c):=by
  apply divisor (z:=y-x) q p (by grind)
  unfold polynomial
  grind

theorem side (p:Box ε (polynomial a b c d x))
    (q:Box ε (polynomial a b c d y)) (r:Box ε (polynomial a b c d z))
    (h:x+1≤y) (l:y+1≤z):
    Box (2*(2*ε)) (a*(x+y+z)+b):=by
  exact divisor (z:=z-x) (divide q r l) (divide p q h) (by grind) (by grind)

theorem span3 (p:Box ε (polynomial a b c d x))
    (q:Box ε (polynomial a b c d y)) (r:Box ε (polynomial a b c d z))
    (m:Box ε (polynomial a b c d w))
    (h:x+1≤y) (l:y+1≤z) (n:z+1≤w):
    rad a≤8*ε:=by
  rw [rad_box,show 8*ε=2*(2*(2*ε)) by grind]
  exact divisor (z:=w-x) (side q r m l n) (side p q r h l) (by grind) (by grind)

theorem ScaledCube.wall (g:Raw s t X Y W R) (h:ScaledCube X U₀ R) (j:e₁∈t)
    (n:NearQuad X U₀ e₁ δ) : 1≤8*δ*(R*R*R):=by
  obtain ⟨a,h,m⟩:=h
  obtain ⟨b,c,d,n⟩:=n
  have o:∀i:Role,Box δ (polynomial a (-b) (-c) (-d) (X (name i e₁))):=by
    intro i
    have y:=n i
    dsimp only at y
    rw [m] at y
    unfold Cube at y
    unfold polynomial
    grind
  obtain ⟨u,v,w⟩:=g.gp e₁ j e₁ j
  have l:=span3 (o .A) (o .B) (o .C) (o .D) u v w
  have hr:0≤R:=by
    have i:=g.bx _ (Array101.Meadow.seen g j .A)
    unfold Box at i
    grind
  have p:=OrderedRing.mul_nonneg (show 0≤8*δ-rad a by grind)
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hr hr) hr)
  grind


/-- Only one successful marked row per bounded normalized motion is needed.
The row and its approximating quadratic may depend on the motion. -/
def Echo (s:List V) (t:List (Quad V)) (X:V→K) (W:Quad V→K×K) (L δ:K):=
  ∀r:Mode V K,Fits t X W r→Peak s r→(∀i∈s,Box L (r.v i))→∃e∈t,NearQuad X r.u e δ

theorem LeanPins.cubic (g:Raw s t X Y W R) (h:Height s t X Y W)
    (d:LeanPins s t X F₀) (b:0≤L) (m:compatible t X (Cube X) V₀ W W₀)
    (e:Echo s t X W L δ) (k:8*δ*(R*R*R)<1):
    ∃U:V→K,Stock s U ∧ ScaledCube X U R ∧
    ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      Stock s Z ∧ (∀p∈F₀,Z p=0) ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*U p) Z W S:=by
  apply d.cubic_excess g h b m
  intro r f p u j
  obtain ⟨_,b,n⟩:=e r f p u
  exact Std.not_le_of_gt k (j.wall g b n)

end Compression
end Ridge
end
end Aperture101.Motion
