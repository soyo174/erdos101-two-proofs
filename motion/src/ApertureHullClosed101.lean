import ApertureHullBase101
/- Upper semicontinuity for fixed incidence slots only, even with collapsing or repeated labels off each marked row. -/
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

def Size (s:List V) (r:Mode V K) (δ:K):Prop:=∀i∈s,Box δ (r.u i) ∧ Box δ (r.v i)

def TraceRow (t:List (Quad V)) (X:V→K) (z:Quad V→V→K):Prop:=
  ∃a b:Quad V→K,∀e∈t,∀i:Role,z e (name i e)=a e*X (name i e)+b e

theorem distinct (q:Gap Net.dots t X) (m:e∈t):X e.b-X e.a≠0:=by
  have z:X e.a+1≤X e.b:=(q _ m _ m).1
  grind

theorem slope_formula (q:Gap Net.dots t X) (h:Net.Shines t X Y W) (m:e∈t):
    (W e).1=(Y e.b-Y e.a)*(X e.b-X e.a)⁻¹:=by
  have:=shine h m .A
  have:=shine h m .B
  have e₀:=Field.inv_mul_cancel (distinct q m)
  simp only [name] at *
  grind only

theorem slope_limit (s₁:Chart s t X Y W)
    (s₂:∀n,Chart s t (XX n) (YY n) (WW n))
    (g:∀i∈s,Follows free (fun n=>XX n i) (X i) ∧ Follows free (fun n=>YY n i) (Y i))
    (m:e∈t):Follows free (fun n=>(WW n e).1) (W e).1:=by
  obtain ⟨a,b⟩:=g e.a (s₁.1 e m .A)
  obtain ⟨c,d⟩:=g e.b (s₁.1 e m .B)
  rw [slope_formula s₁.2.1 s₁.2.2 m]
  exact Dial.transfer ((d.sub b).prod ((c.sub a).inv (distinct s₁.2.1 m)))
    (free.all (fun n=>slope_formula (s₂ n).2.1 (s₂ n).2.2 m))

theorem row_limit {f:Quad V→V→K} {ff:Nat→Quad V→V→K}
    (q:Gap Net.dots t X) (g:∀n,TraceRow t X (ff n))
    (h:∀e∈t,∀i:Role,Follows free (fun n=>ff n e (name i e)) (f e (name i e))):
    TraceRow t X f:=by
  let a:=fun e=>(f e e.b-f e e.a)*(X e.b-X e.a)⁻¹
  refine ⟨a,fun e=>f e e.a-a e*X e.a,?_⟩
  intro e m i
  have n₀:=(h e m .B).sub (h e m .A)
  have h₀:=n₀.prod (Follows.fixed free (X e.b-X e.a)⁻¹)
  have h₁:=h₀.prod (Follows.fixed free (X (name i e)))
  have h₂:=h₀.prod (Follows.fixed free (X e.a))
  apply same_limit (h e m i) (sum_limit h₁ ((h e m .A).sub h₂)) ((agree_iff ..).mpr ?_)
  apply free.all
  intro n
  obtain ⟨u,v,d⟩:=g n
  have r:=d e m .A
  have b:=d e m .B
  have c:=d e m i
  have z:=Field.inv_mul_cancel (distinct q m)
  simp only [name] at r b c ⊢
  grind only

theorem lift_limit (q:Chart s t X Y W) (g:∀n,Scalar t X (ZZ n))
    (h:∀p∈s,Follows free (fun n=>ZZ n p) (Z p)): Scalar t X Z:=by
  exact row_limit (f:=fun _=>Z) (ff:=fun n _=>ZZ n) q.2.1 g
    (fun e m i=>h _ (q.1 e m i))

theorem mixed_limit (q:Chart s t X Y W)
    (g:∀e∈t,Follows free (fun n=>(WW n e).1) (W e).1)
    (p:∀n,Fits t X (WW n) (rr n))
    (h:∀i∈s,Follows free (fun n=>(rr n).u i) (r.u i) ∧
      Follows free (fun n=>(rr n).v i) (r.v i)):
    Fits t X W r:=by
  let f:=fun e i=>r.v i-(W e).1*r.u i
  let z:=fun n e i=>(rr n).v i-(WW n e).1*(rr n).u i
  have g₀:∀n,TraceRow t X (z n):=by
    intro n
    obtain ⟨S,j⟩:=p n
    exact ⟨fun e=>(S e).1,fun e=>(S e).2,j⟩
  have h₀:∀e∈t,∀i:Role,Follows free (fun n=>z n e (name i e)) (f e (name i e)):=by
    intro e m i
    obtain ⟨a,b⟩:=h _ (q.1 e m i)
    exact b.sub ((g e m).prod a)
  obtain ⟨a,b,w⟩:=row_limit q.2.1 g₀ h₀
  exact ⟨fun e=>(a e,b e),w⟩

theorem rep_limit (q:Chart s t X Y W) (p:∀n,Rep t X X' Y' (rr n) (ZZ n))
    (g:∀i∈s,Follows free (fun n=>ZZ n i) (Z i))
    (h:∀i∈s,Follows free (fun n=>(rr n).u i) (r.u i) ∧
      Follows free (fun n=>(rr n).v i) (r.v i)):
    Rep t X X' Y' r Z:=by
  exact ⟨lift_limit q (fun n=>(p n).1) g,
    lift_limit q (ZZ:=fun n i=>(rr n).u i-X' i*ZZ n i) (fun n=>(p n).2.1)
      (fun i m=>(h i m).1.sub ((Follows.fixed free (X' i)).prod (g i m))),
    lift_limit q (ZZ:=fun n i=>(rr n).v i-Y' i*ZZ n i) (fun n=>(p n).2.2)
      (fun i m=>(h i m).2.sub ((Follows.fixed free (Y' i)).prod (g i m)))⟩

end Hull
end Ridge
end
end Aperture101.Motion
