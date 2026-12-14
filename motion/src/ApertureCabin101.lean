import ApertureBrake101
/- Pin any compatible motion at any minimal determining set of actual scalar lifts. -/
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

def LeanPins (s:List V) (t:List (Quad V)) (X:V→K) (F:List V):Prop:=
  Controls s t X F ∧ ∀G:List V,G⊆F→Controls s t X G→F⊆G

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem LeanPins.cardinal (d:LeanPins s t X F₀) (h:p∈F₀):
    ∃z:V→K,∃a b:Quad V→K,Lift t X z a b ∧ z p≠0 ∧ ∀i∈F₀,i≠p→z i=0:=by
  classical
  let G:=F₀.filter (fun i=>decide (i≠p))
  have sub:G⊆F₀:=by intro i m;exact (List.mem_filter.mp m).1
  apply Classical.byContradiction;intro f
  have c:Controls s t X G:=by
    intro z a b l m
    apply d.1 _ _ _ l
    have t:∀i∈F₀,i≠p→z i=0:=by
      intro i j n
      exact m i (List.mem_filter.mpr ⟨j,decide_eq_true n⟩)
    intro i j
    by_cases n:i=p
    · subst i
      exact Classical.byContradiction (fun q=>f ⟨z,a,b,l,q,t⟩)
    exact t _ j n
  have e:=List.mem_filter.mp (d.2 G sub c h)
  exact of_decide_eq_true e.2 rfl

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem LeanPins.center (d:LeanPins s t X F₀) (a:Fits t X W r) (f:G₀⊆F₀):
    ∃r':Mode V K,Fits t X W r' ∧ r'.u=r.u ∧ stopped G₀ r':=by
  induction G₀ with
  | nil=>exact ⟨r,a,rfl,by intro i h;contradiction⟩
  | cons p G ih=>
    obtain ⟨b,k,u,v⟩:=ih (fun _ h=>f (List.mem_cons_of_mem _ h))
    obtain ⟨z,m,n,h,j,g⟩:=d.cardinal (f (List.mem_cons_self ..))
    let h₀:Mode V K:=⟨fun _=>0,z⟩
    have hv:Fits t X W h₀:=by
      refine ⟨fun e=>(m e,n e),?_⟩
      intro e s i
      simp only [h₀]
      have:=h e s i
      grind
    let c:=b.v p*(z p)⁻¹
    refine ⟨_,(fits_linear _ _ _).reset_ok k hv c,?_,?_⟩
    · funext i
      simp only [reset,h₀,u]
      grind
    intro i h
    change b.v i-c*z i=0
    by_cases e:i=p
    · subst i
      have:=Field.inv_mul_cancel j
      unfold c
      grind
    rw [g i (f h) e,v i ((List.mem_cons.mp h).resolve_left e)]
    grind


theorem LeanPins.stow (g:Raw s t X Y W R) (h:Height s t X Y W)
    (d:LeanPins s t X F₀) (b:0≤L) (v:Fits t X W r) (n:Peak s r)
    (test:∀r':Mode V K,Fits t X W r'→r'.u=r.u→¬(∀i∈s,Box L (r'.v i))):
    ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      Stock s Z ∧ (∀p∈F₀,Z p=0) ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*r.u p) Z W S:=by
  obtain ⟨a,k,f,j⟩:=d.center v (List.Subset.refl F₀)
  have m:Peak s a:=by unfold Peak Small;rw [f];exact n
  have u:=drives g h k m j b (test _ k f)
  rw [f] at u
  exact u

def Cube (X:V→K) (p:V) := X p*X p*X p

def ScaledCube (X U:V→K) (R:K):=∃a:K,1≤rad a*(R*R*R) ∧ ∀p,U p=a*Cube X p

theorem scaled (g:Raw s t X Y W R) (h:Height s t X Y W)
    (m:compatible t X (Cube X) V₀ W W₀):
    ∃r:Mode V K,Fits t X W r ∧ Peak s r ∧ ScaledCube X r.u R:=by
  let r:Mode V K:=⟨Cube X,V₀⟩
  have v:Fits t X W r:=⟨W₀,m⟩
  have q:¬Quiet s r:=by
    intro b
    obtain ⟨e,j,_⟩:=h.rise
    have u:X e.a*X e.a*X e.a=0:=b _ (Array101.Meadow.seen g j .A)
    have t:X e.b*X e.b*X e.b=0:=b _ (Array101.Meadow.seen g j .B)
    have l:X e.a+1≤X e.b:=(g.gp e j e j).1
    have m:∀a:K,a*a*a=0→a=0:=by
      intro z h
      by_cases zz:z=0
      · exact zz
      have:=Field.inv_mul_cancel zz
      grind
    exact absurd l (by have:=m _ u;have:=m _ t;grind)
  obtain ⟨a,l⟩:=scale_peak q
  refine ⟨_,(fits_linear _ _ _).scale_ok v a,l,a,?_,fun p=>rfl⟩
  obtain ⟨i,k,z⟩:=l.2
  have e:=(rad_box _ _).mpr (g.bx i k)
  rw [←z]
  exact product (Std.le_refl _) (product (product e e) e)

/-- An obstructed cubic gives a new normalized soft column vanishing at every
selected exact pin, with a nonzero, prescribed first-order error term. -/
theorem LeanPins.cubic_excess (g:Raw s t X Y W R) (h:Height s t X Y W)
    (d:LeanPins s t X F₀) (b:0≤L) (m:compatible t X (Cube X) V₀ W W₀)
    (test:∀r:Mode V K,Fits t X W r→Peak s r→(∀i∈s,Box L (r.v i))→¬ScaledCube X r.u R):
    ∃U:V→K,Stock s U ∧ ScaledCube X U R ∧
    ∃c:K,0<c ∧ c*L<1 ∧ ∃Z:V→K,∃S:Quad V→K×K,
      Stock s Z ∧ (∀p∈F₀,Z p=0) ∧ Soft t X Z S (2*c) ∧
      compatible t X (fun p=>c*U p) Z W S:=by
  obtain ⟨r,f,p,a⟩:=scaled g h m
  refine ⟨_,p,a,d.stow g h b f p ?_⟩
  intro r' v e x
  apply test r' v _ x
  · rw [e];exact a
  unfold Peak Small
  rw [e];exact p

end Compression
end Ridge
end
end Aperture101.Motion
