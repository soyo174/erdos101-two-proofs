import ApertureNail101
import ReedHeight101
/- Affine projections of a bounded realization, including their action on row coordinates. -/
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


abbrev Code (m:Nat) := Option (Fin (m+1))

def linear (c:Code m→K) := dot (fun i=>c (some i))

def survey (c:Code m→K) (q:Fin (m+1)→K) := c none+linear c q

def rays (c:Code m→K) (p:Fin m×Bool→K) (i:Bool) :=
  if i then linear c (Fin.cases (motive:=fun _=>K) 1 (fun j=>p (j,true)))
  else survey c (Fin.cases (motive:=fun _=>K) 0 (fun j=>p (j,false)))

def budget (d:Nat) (R:K) (i:Code m):K:=
  match i with
  | none=>rent d R
  | some j=>toll d R (unit j)

variable {c₁:Code m→K} {q₁:Fin (m+1)→K}

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem linear_good (c:Code m→K):Linear (linear c):=Array101.Harp.dot_linear _

theorem survey_limit_poly {G:(ι→K)→Code m→K} {P:(ι→K)→Fin (m+1)→K}
    (g:∀i,Polished (fun z=>G z i)) (p:∀i,Polished (fun z=>P z i)):
    Polished (fun z=>linear (G z) (P z)):=by
  have h (l:List (Fin (m+1))):
      Polished (fun z=>Variation.tot l (fun i=>G z (some i)*P z i)):=by
    induction l with
    | nil=>exact .lit _
    | cons i l ih=>exact ((g (some i)).mul (p i)).sum ih
  exact h _

theorem rays_good {G:(ι→K)→Code m→K} {P:(ι→K)→Fin m×Bool→K}
    (g:∀i,Polished (fun z=>G z i)) (p:∀i,Polished (fun z=>P z i)) (i:Bool):
    Polished (fun z=>rays (G z) (P z) i):=by
  have a (u:K) (b:Bool):Polished (fun z=>linear (G z)
      (Fin.cases (motive:=fun _=>K) u (fun j=>P z (j,b)))):=by
    apply survey_limit_poly g
    intro i
    cases i using Fin.cases with
    | zero=>simp only [Fin.cases_zero];exact .lit _
    | succ j=>simp only [Fin.cases_succ];exact p _
  cases i
  · exact (g none).sum (a _ _)
  exact a _ _

theorem rays_onto (h:∃q:Fin (m+1)→K,q 0=0 ∧ linear c₁ q≠0) (v:Bool→K):
    ∃p:Fin m×Bool→K,rays c₁ p=v:=by
  obtain ⟨q,qz,qn⟩:=h
  have hit (x y:K):∃u:Fin (m+1)→K,u 0=x ∧ linear c₁ u=y:=by
    let f:=fun _:Fin (m+1)=>x
    let a:=(y-linear c₁ f)*(linear c₁ q)⁻¹
    refine ⟨fun i=>f i+a*q i,by simp [f,qz,Semiring.mul_zero,Semiring.add_zero],?_⟩
    rw [linear_good c₁ f q a]
    unfold a
    rw [Semiring.mul_assoc,Field.inv_mul_cancel qn]
    grind
  obtain ⟨a,ax,ay⟩:=hit 1 (v true)
  obtain ⟨b,bx,by₀⟩:=hit 0 (v false-c₁ none)
  let p:=bundle a b
  have aa:Fin.cases (motive:=fun _=>K) 1 (fun j=>p (j,true))=a:=by
    funext i;cases i using Fin.cases <;> simp [p,bundle,ax]
  have bb:Fin.cases (motive:=fun _=>K) 0 (fun j=>p (j,false))=b:=by
    funext i;cases i using Fin.cases <;> simp [p,bundle,bx]
  exact ⟨p,by funext i;cases i <;> simp [rays,survey,aa,bb,ay,by₀] <;> grind⟩

end algebra

theorem real_image (r:Raw s t X Y W R) (fr:Frame s t X Y₀ J R) (h:Height s t X Y W):
    ∃c:Code m→K,(∀i,Box (budget J R i) (c i)) ∧ ∀i∈s,Y i=survey c (Y₀ i):=by
  have z:Lift t X Y (fun e=>(W e).1) (fun e=>(W e).2):=by
    intro e u j
    exact r.sh e u _ (chosen j e)
  obtain ⟨b,l,hl,a⟩:=fr.spans Y ⟨_,_,z⟩
  let c:Code m→K:=fun i=>match i with | none=>b | some j=>l (unit j)
  have small (p:V) (hp:p∈s):rad (b+l (Y₀ p))≤1:=by
    rw [←a _ hp]
    exact (rad_box ..).mpr (h.small p hp)
  refine ⟨c,?_,?_⟩
  · intro i
    apply (rad_box ..).mp
    cases i with
    | none=>simpa [budget,c,Semiring.mul_one] using fr.intercept _ hl b 1 (by grind) small
    | some j=>simpa [budget,c,Semiring.mul_one] using fr.test (unit j) _ hl b 1 (by grind) small
  intro i hi
  exact (a i hi).trans (congrArg (fun u=>b+u) (hl.dot_units _))

theorem image_at (r:Raw s t X Y W R) (fr:Frame s t X Y₀ J R)
    (l:ArrayLift t X (List.finRange (m+1)) Y₀ σ₀ τ₀ L)
    (a:∀i∈s,Y i=survey c₁ (Y₀ i)) (v:e₁∈t):
    rays c₁ (bundle (σ₀ e₁) (τ₀ e₁)) true=(W e₁).1 ∧
    rays c₁ (bundle (σ₀ e₁) (τ₀ e₁)) false=(W e₁).2:=by
  have k:σ₀ e₁ 0=1 ∧ τ₀ e₁ 0=0:=by
    apply dual_single r v
    intro o
    rw [←l.lines 0 (List.mem_finRange _) e₁ v o];simp only [fr.first];grind
  have aa:Fin.cases (motive:=fun _=>K) 1
      (fun j=>bundle (σ₀ e₁) (τ₀ e₁) (j,true))=σ₀ e₁:=by
    funext i;cases i using Fin.cases <;> simp [bundle,k.1]
  have bb:Fin.cases (motive:=fun _=>K) 0
      (fun j=>bundle (σ₀ e₁) (τ₀ e₁) (j,false))=τ₀ e₁:=by
    funext i;cases i using Fin.cases <;> simp [bundle,k.2]
  simp only [rays,if_true,Bool.false_eq_true,if_false,aa,bb,survey]
  apply dual_single r v
  intro o
  exact (lit_from l (linear_good c₁) (c₁ none) _ v o).symm.trans
    ((a _ (designate r.gr o _ v)).symm.trans (r.sh _ v _ (chosen o e₁)))

end Ridge
end
end Aperture101.Motion
