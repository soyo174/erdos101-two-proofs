import ApertureHitch101
/- Exact excess angular width forces a near scalar with arbitrary prescribed zeros and an exact weighted cubic-error identity. -/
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

def Armed (s:List V) (F₁:List (Mode V K)):Prop:=
  ∀w:List K,0<Slurry.load w F₁.length→Quiet s (blend F₁ w)→¬stopped s (blend F₁ w)

theorem pinned (g:Raw s t X Y W R) (d:Controls s t X F₀)
    (q:Armed s F₁) (v:∀r∈F₁,Fits t X W r) (n:F₀.length<F₁.length):
    ∃w:List K,∃c:K,0<Slurry.load w F₁.length ∧
      Peak s (scale (blend F₁ w) c) ∧ Fits t X W (scale (blend F₁ w) c) ∧
      stopped F₀ (scale (blend F₁ w) c):=by
  obtain ⟨w,p,zero⟩:=Slurry.collapse (fun i=>F₁.map (fun a=>a.v i)) (by simp) n
  have z:stopped F₀ (blend F₁ w):=zero
  have b:=blended v w
  have m:¬Quiet s (blend F₁ w):=by
    intro e
    apply q w p e
    obtain ⟨S,a⟩:=b
    have l:Lift t X (blend F₁ w).v (fun e=>(S e).1) (fun e=>(S e).2):=by
      intro j f i
      have:=a j f i
      rw [e _ (Array101.Meadow.seen g f i)] at this
      grind
    exact d _ _ _ l z
  obtain ⟨c,k⟩:=scale_peak m
  refine ⟨w,c,p,k,(fits_linear _ _ _).scale_ok b c,?_⟩
  intro i j;change c*(blend F₁ w).v i=0;rw [z i j];grind

def Stock (s:List V) (U:V→K):Prop:=
  (∀p∈s,rad (U p)≤1) ∧ ∃p∈s,rad (U p)=1

def Tall (s:List V) (r:Mode V K) (L:K):Prop:=
  ¬(∀p∈s,Box L (r.v p))

theorem surplus (b:0≤L) (p:Tall s r L):
    ∃c:K,0<c ∧ c*L<1 ∧ Stock s (scale r c).v:=by
  let u:Mode V K:=⟨r.v,fun _=>0⟩
  have z:¬Quiet s u:=by
    intro k;apply p;intro i m
    have e:r.v i=0:=k i m;rw [e];unfold Box;grind
  obtain ⟨i,q,m,g⟩:=(summit _ _).resolve_left z
  let w:=rad (u.u i)
  have v:L<w:=by
    apply Classical.byContradiction;intro f
    apply p;intro j h
    rw [←rad_box];change rad (u.u j)≤L
    have:=g j h;grind
  have e:=Field.inv_mul_cancel (by grind:w≠0)
  have l:0<w⁻¹:=by
    apply Classical.byContradiction;intro t
    have c:=OrderedRing.mul_nonneg (by grind:0≤ -w⁻¹) (by grind:0≤w)
    grind
  have x:=OrderedRing.mul_pos l (show 0<w-L by grind)
  have k:rad w⁻¹=w⁻¹:=by unfold rad;split <;>grind
  refine ⟨w⁻¹,l,by grind,?_,i,q,?_⟩
  · intro j y
    change rad (w⁻¹*u.u j)≤1;rw [mag_mul,k]
    have t:=OrderedRing.mul_nonneg (Std.le_of_lt l) (show 0≤w-rad (u.u j) by have:=g j y;grind)
    grind
  change rad (w⁻¹*u.u i)=1;rw [mag_mul,k];exact e

theorem drives (g:Raw s t X Y W R) (h:Height s t X Y W)
    (p:Fits t X W r) (m:Peak s r) (j:stopped F₀ r) (b:0≤L) (o:Tall s r L):
    ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      Stock s Z ∧ (∀p∈F₀,Z p=0) ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*r.u p) Z W S:=by
  obtain ⟨c,k,a,z⟩:=surplus b o
  obtain ⟨S,q⟩:=(fits_linear _ _ _).scale_ok p c
  refine ⟨_,k,a,(scale r c).v,S,z,?_,?_,q⟩
  · intro i y;change c*r.v i=0;rw [j i y];grind
  intro e y i
  have f:=q e y i
  have w:=m.1 _ (Array101.Meadow.seen g y i)
  have x:rad ((scale r c).u (name i e))≤c:=by
    change rad (c*r.u (name i e))≤c
    have v:=product (Std.le_refl (rad c)) w
    rw [Semiring.mul_one,show rad c=c by unfold rad;split <;>grind] at v
    exact v
  have v:=product (Array101.Reed.slope g h y) x
  rw [←rad_box,←f]
  rw [show (scale r c).v (name i e)-((scale r c).v (name i e)-
    (W e).1*(scale r c).u (name i e))=(W e).1*(scale r c).u (name i e) by grind]
  exact v


/-- The excess survives even with arbitrary prescribed pin labels.
The new approximate column has an exact first-order remainder. -/
theorem soft_excess (g:Raw s t X Y W R) (h:Height s t X Y W)
    (d:Controls s t X F₀) {J₀:(V→K)→Prop} (q:Refractory s J₀ F₁)
    (v:∀r∈F₁,Fits t X W r) (n:F₀.length<F₁.length)
    (b:0≤L) (test:∀r:Mode V K,Fits t X W r→Peak s r→(∀i∈s,Box L (r.v i))→¬J₀ r.u):
    ∃U:V→K,Stock s U ∧ J₀ U ∧ ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      Stock s Z ∧ (∀p∈F₀,Z p=0) ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*U p) Z W S:=by
  obtain ⟨w,i,m,k,f,o⟩:=pinned g d (fun a l=>(q a l).1) v n
  have j:=(q w m).2 i k
  exact ⟨_,k,j,drives g h f k o b (fun e=>test _ f k e j)⟩

end Compression
end Ridge
end
end Aperture101.Motion
