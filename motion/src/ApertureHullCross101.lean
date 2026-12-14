import ApertureHullExact101
/- Projective denominator transport of both scalar lifts and full motion spaces, for a finite marked pattern. -/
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

def times (J Z:V→K):V→K:=fun i=>J i*Z i

def Bases (s:List V) (t:List (Quad V)) (X X':V→K) (J:V→K):Prop:=
  (∀i∈s,J i≠0) ∧ Scalar t X J ∧ Scalar t X (times J X')

def Cross (_s:List V) (t:List (Quad V)) (X X':V→K) (J:V→K):Prop:=
  ∀Z, Scalar t X' Z ↔ Scalar t X (times J Z)

variable {J₀:V→K}

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem invert_step (a:K) (q:b≠0):b*(a*b⁻¹)=a:=by
  have:=Field.inv_mul_cancel q
  grind

theorem Bases.into (q:Bases s t X X' J₀) (f:Scalar t X' Z):
    Scalar t X (times J₀ Z):=by
  obtain ⟨i,j,h⟩:=f
  obtain ⟨p,r,k⟩:=q.2.1
  obtain ⟨v,w,l⟩:=q.2.2
  refine ⟨fun e=>i e*v e+j e*p e,fun e=>i e*w e+j e*r e,?_⟩
  intro e m a
  have:=h e m a
  have:=k e m a
  have:=l e m a
  unfold times at *
  grind only

theorem Bases.lower (q:Bases s t X X' J₀) (g:Fits t X' W' r):
    Fits t X W' ⟨times J₀ r.u,times J₀ r.v⟩:=by
  obtain ⟨S,h⟩:=g
  obtain ⟨p,c,k⟩:=q.2.1
  obtain ⟨v,w,l⟩:=q.2.2
  refine ⟨fun e=>((S e).1*v e+(S e).2*p e,(S e).1*w e+(S e).2*c e),?_⟩
  intro e m a
  have:=h e m a
  have:=k e m a
  have:=l e m a
  unfold times at *
  grind only

theorem outside (h:Scalar t X Z) (m:e∈t) (q:X e.b-X e.a≠0)
    (a:Z e.a=0) (b:Z e.b=0) (i:Role):Z (name i e)=0:=by
  obtain ⟨p,c,k⟩:=h
  have:=k e m .A
  have:=k e m .B
  have:=k e m i
  simp only [name] at *
  have:=Field.inv_mul_cancel q
  grind only

theorem stage (q:Bases s t X X' J₀) (p:Seen s t) (n:X e.b-X e.a≠0)
    (h:Scalar t X (times J₀ Z)) (m:e∈t)
    (u:Z e.a=a*X' e.a+b) (v:Z e.b=a*X' e.b+b) (i:Role):
    Z (name i e)=a*X' (name i e)+b:=by
  have work:=affine (affine h q.2.2 (-a)) q.2.1 (-b)
  have aa:=outside work m n (by unfold times;grind only) (by unfold times;grind only) i
  have bb:=Field.inv_mul_cancel (q.1 (name i e) (p _ m i))
  unfold times at aa
  grind only

theorem up (q:Bases s t X X' J₀) (ch:Cross s t X X' J₀)
    (p:Seen s t)
    (m:Rep t X X' Y' ⟨times J₀ r.u,times J₀ r.v⟩ Z):
    Rep t X' X' Y' r (fun i=>Z i*(J₀ i)⁻¹):=by
  have lift:∀{z z':V→K},Scalar t X z→(∀i∈s,times J₀ z' i=z i)→Scalar t X' z':=by
    rintro z z' ⟨a,b,h⟩ t₀
    apply (ch _).mpr
    refine ⟨a,b,?_⟩
    intro e l i;rw [t₀ _ (p _ l i)];exact h _ l i
  refine ⟨lift m.1 (fun i a=>invert_step _ (q.1 i a)),lift m.2.1 ?_,lift m.2.2 ?_⟩
  · intro i a
    have:=invert_step (Z i) (q.1 i a)
    unfold times
    grind only
  intro i a
  have:=invert_step (Z i) (q.1 i a)
  unfold times
  grind only

end

theorem cross (q:Bases s t X X' J₀) (p:Seen s t) (g:Gap Net.dots t X)
    (g':Gap Net.dots t X'): Cross s t X X' J₀:=by
  intro Z
  refine ⟨q.into,?_⟩
  intro h
  let a:=fun e:Quad V=>(Z e.b-Z e.a)*(X' e.b-X' e.a)⁻¹
  refine ⟨a,fun e=>Z e.a-a e*X' e.a,?_⟩
  intro e m i
  refine stage q p (distinct g m) h m (by grind only) ?_ i
  have:=Field.inv_mul_cancel (distinct g' m)
  unfold a
  grind only

end Hull
end Ridge
end
end Aperture101.Motion
