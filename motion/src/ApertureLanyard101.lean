import ApertureCalipers101
/- A bounded normalized vertical mode at definite distance from every true scalar lift, with an exact first-order departure. -/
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

def Clear (s:List V) (t:List (Quad V)) (X Z:V→K):Prop:=
  ∀(z:V→K) (a b:Quad V→K),Lift t X z a b→∃p∈s,1<2*rad (Z p-z p)

def Feasible (s:List V) (t:List (Quad V)) (X:V→K) (W:Quad V→K×K)
    (r:Mode V K) (c:K):Prop:=
  0<c ∧ ∃a:Mode V K,Fits t X W a ∧ (∀i,a.u i=c*r.u i) ∧
    ∀i∈s,rad (a.v i)≤1

theorem Feasible.cap (q:Feasible s t X W r c)
    (test:∀a:Mode V K,Fits t X W a→a.u=r.u→Tall s a L):c*L<1:=by
  obtain ⟨p,a,f,v,b⟩:=q
  have z:=Field.inv_mul_cancel (by grind:c≠0)
  apply Classical.byContradiction;intro k
  apply test _ ((fits_linear _ _ _).scale_ok f c⁻¹)
  · funext i;change c⁻¹*a.u i=_
    rw [v];grind
  intro i m
  rw [←rad_box]
  change rad (c⁻¹*a.v i)≤_
  have w:=product (Std.le_refl (rad c⁻¹)) (b i m)
  have t:0≤c⁻¹:=by
    apply Classical.byContradiction;intro h
    have:=OrderedRing.mul_pos (show 0< -c⁻¹ by grind) p
    grind
  have:=OrderedRing.mul_nonneg t (show 0≤c*L-1 by grind)
  rw [show c⁻¹*(c*L-1)=L-c⁻¹ by grind] at this
  rw [show rad c⁻¹=c⁻¹ by unfold rad;split <;>grind] at w
  grind

theorem Feasible.room (q:Fits t X W r) (b:1≤L)
    (test:∀a:Mode V K,Fits t X W a→a.u=r.u→Tall s a L) :
    ∃c:K,Feasible s t X W r c:=by
  obtain ⟨c,p,_,s⟩:=surplus (by grind:0≤L) (test _ q rfl)
  exact ⟨c,p,_,(fits_linear _ _ _).scale_ok q c,fun _=>rfl,s.1⟩

theorem Feasible.away (q:Feasible s t X W r c)
    (p:¬Feasible s t X W r (2*c)):
    ∃a:Mode V K,Fits t X W a ∧ (∀i,a.u i=c*r.u i) ∧
    (∀i∈s,rad (a.v i)≤1) ∧ Clear s t X a.v:=by
  obtain ⟨k,a,f,u,m⟩:=q
  refine ⟨a,f,u,m,?_⟩
  intro z j l h
  let o:Mode V K:=⟨fun _=>0,z⟩
  have b:Fits t X W o:=by
    refine ⟨fun e=>(j e,l e),?_⟩
    intro e n i
    simp only [o]
    have:=h e n i
    grind
  apply Classical.byContradiction;intro w
  apply p
  have v:=fits_linear t X W
  refine ⟨by grind,_,v.scale_ok (v.reset_ok f b 1) 2,?_,?_⟩
  · intro i;have:=u i
    simp only [scale,reset,o]
    grind
  intro i n
  have e:2*rad (a.v i-z i)≤1:=by
    apply Classical.byContradiction;intro l
    exact w ⟨i,n,by grind⟩
  simp only [scale,reset,o,Semiring.one_mul]
  rw [mag_mul,show rad (2:K)=2 by unfold rad;split <;>grind]
  exact e

theorem Feasible.edge (cp:Supremum K) (b:1≤L) (v:Fits t X W r)
    (test:∀a:Mode V K,Fits t X W a→a.u=r.u→Tall s a L):
    ∃c:K,Feasible s t X W r c ∧ ¬Feasible s t X W r (2*c):=by
  obtain ⟨c,q⟩:=Feasible.room v b test
  have i:∀e:K,Feasible s t X W r e→e≤1:=by
    intro e z
    have t:=z.cap test
    have:=OrderedRing.mul_pos z.1 (show 0<L by grind)
    have:=OrderedRing.mul_nonneg (Std.le_of_lt z.1) (show 0≤L-1 by grind)
    grind
  obtain ⟨m,h,d⟩:=cp _ ⟨c,q⟩ ⟨1,i⟩
  have p:=h c q
  have j:=q.1
  apply Classical.byContradiction;intro no
  have l:=Field.inv_mul_cancel (show (2:K)≠0 by grind)
  have t:m≤(2:K)⁻¹*m:=by
    apply d;intro x k
    have e:=h (2*x) (Classical.byContradiction (fun r=>no ⟨x,k,r⟩))
    grind
  grind


/-- Any unpriceable horizontal direction produces an extra uniformly
independent near-scalar, with no rank assumption and no need to condition a
selected set of pins. -/
theorem deflation (cp:Supremum K) (g:Raw s t X Y W R) (h:Height s t X Y W)
    (b:1≤L) (v:Fits t X W r) (n:Peak s r)
    (test:∀a:Mode V K,Fits t X W a→a.u=r.u→Tall s a L):
    ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      (∀i∈s,rad (Z i)≤1) ∧ Clear s t X Z ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*r.u p) Z W S:=by
  obtain ⟨c,q,p⟩:=Feasible.edge cp b v test
  obtain ⟨a,⟨S,f⟩,m,d,k⟩:=q.away p
  have j:=q.1
  refine ⟨c,j,q.cap test,a.v,S,d,k,?_,?_⟩
  · intro e y i
    have w:=n.1 _ (Array101.Meadow.seen g y i)
    have x:rad (a.u (name i e))≤c:=by
      rw [m]
      have l:=product (Std.le_refl (rad c)) w
      rw [Semiring.mul_one,show rad c=c by unfold rad;split <;>grind] at l
      exact l
    have v:=product (Array101.Reed.slope g h y) x
    rw [←rad_box,←f e y i]
    rw [show a.v (name i e)-(a.v (name i e)-(W e).1*a.u (name i e))=
      (W e).1*a.u (name i e) by grind]
    exact v
  intro e y i
  have k:=f e y i
  rw [m] at k
  exact k

/-- Deflation for the possible cubic exception. Even one row of angular
quadratic approximation for each bounded motion suffices. -/
theorem cubic_escape (cp:Supremum K) (g:Raw s t X Y W R) (h:Height s t X Y W)
    (b:1≤L) (m:compatible t X (Cube X) V₀ W W₀)
    (e:Echo s t X W L δ) (k:8*δ*(R*R*R)<1):
    ∃U:V→K,Stock s U ∧ ScaledCube X U R ∧
    ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      (∀i∈s,rad (Z i)≤1) ∧ Clear s t X Z ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*U p) Z W S:=by
  obtain ⟨r,f,p,a⟩:=scaled g h m
  refine ⟨_,p,a,deflation cp g h b f p ?_⟩
  intro r' v l x
  have u:Peak s r':=by unfold Peak Small;rw [l];exact p
  have q:ScaledCube X r'.u R:=by rw [l];exact a
  obtain ⟨_,b,n⟩:=e r' v u x
  exact Std.not_le_of_gt k (q.wall g b n)

end Compression
end Ridge
end
end Aperture101.Motion
