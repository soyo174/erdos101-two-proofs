import ApertureHullFlow101
/- Exact local mixed interpolation with uniform linear control of the denominator on a fixed pattern. -/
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

theorem divide (q:0<δ) (g:Box θ (δ*x)):Box (δ⁻¹*θ) x:=by
  have e:=Field.inv_mul_cancel (by grind:δ≠0)
  have f:=bound (show 0≤δ⁻¹ by have:=pos_inv q;grind) g
  rwa [show δ⁻¹*(δ*x)=x by grind only] at f

theorem smaller (d:0≤c) (l:0<θ) (g:Box ((1-c)*θ) x):Box θ x:=by
  have:=OrderedRing.mul_nonneg d (show 0≤θ by grind)
  unfold Box at *;grind

theorem close_limit (cp:Supremum K) (q:Chart s t X Y W) (u:0<δ) (l:0<θ)
    (b:∀n,0≤C₀ n ∧ C₀ n≤tiny K n ∧ Rep t X X' Y' (rr n) (ZZ n) ∧
      Size s (reset r (rr n) 1) (C₀ n) ∧ ∀i∈s,Box ((1-C₀ n)*θ) (δ*ZZ n i)):
    ∃Z,Rep t X X' Y' r Z ∧ ∀i∈s,Box θ (δ*Z i):=by
  let Z:=fun i=>read (fun n=>ZZ n i)
  have z:∀n,∀i∈s,Box θ (δ*ZZ n i):=fun n i m=>smaller (b n).1 l ((b n).2.2.2.2 i m)
  have f:∀i∈s,Follows free (fun n=>ZZ n i) (Z i):=
    fun i m=>reads cp (free.all (fun n=>divide u (z n i m)))
  have h:∀i∈s,Follows free (fun n=>(rr n).u i) (r.u i) ∧
      Follows free (fun n=>(rr n).v i) (r.v i):=by
    intro i m
    constructor
    · refine tiny_self cp ?_
      intro n
      have:=((b n).2.2.2.1 i m).1
      have:=(b n).2.1
      simp only [reset] at *
      unfold Box at *
      grind only
    refine tiny_self cp ?_
    intro n
    have:=((b n).2.2.2.1 i m).2
    have:=(b n).2.1
    simp only [reset] at *
    unfold Box at *
    grind only
  refine ⟨Z,rep_limit q (fun n=>(b n).2.2.1) f h,?_⟩
  intro i m
  exact Dial.sealed ((Follows.fixed free δ).prod (f i m)) (free.all (fun n=>z n i m))

theorem solve_unit (cp:Supremum K) (q:Chart s t X Y W) (g:Net.Shines t X' Y' W')
    (k:θ+θ=1) (l:0<θ) (u:0<δ) (w:Retry s t X X' Y' W' δ θ)
    (p:Fits t X W' r) (d:Size s r 1):
    ∃Z,Rep t X X' Y' r Z ∧ ∀i∈s,Box θ (δ*Z i):=by
  have m:=fun n=>squeeze cp (Attempt s t X X' Y' r δ θ) k l
    (attempt_zero d t X X' Y' δ θ) (fun _ f a=>advance g k w p f a) (tiny_pos K n)
  let c:=fun n=>choose (m n)
  let rr:=fun n=>choose (choose_spec (m n)).2.2
  let ZZ:=fun n=>choose (choose_spec (choose_spec (m n)).2.2)
  refine close_limit (C₀:=c) (rr:=rr) (ZZ:=ZZ) cp q u l ?_
  intro n
  have b:=choose_spec (m n)
  exact ⟨b.1,b.2.1,choose_spec (choose_spec b.2.2)⟩

theorem solve (cp:Supremum K) (q:Chart s t X Y W) (g:Net.Shines t X' Y' W')
    (k:θ+θ=1) (l:0<θ) (u:0<δ) (w:Retry s t X X' Y' W' δ θ)
    (p:Fits t X W' r) (d:0<c) (f:Size s r c):
    ∃Z,Rep t X X' Y' r Z ∧ ∀i∈s,Box (c*θ) (δ*Z i):=by
  obtain ⟨Z,j,v⟩:=solve_unit cp q g k l u w ((fits_linear t X W').scale_ok p c⁻¹)
    (fun i m=>⟨unit d (f i m).1,unit d (f i m).2⟩)
  have n:=Field.inv_mul_cancel (by grind:c≠0)
  have eq:Compression.scale (Compression.scale r c⁻¹) c=r:=by
    cases r;unfold Compression.scale;congr <;> funext i <;> grind only
  have a:=j.scale c
  rw [eq] at a
  refine ⟨_,a,?_⟩
  intro i b
  rw [show δ*(c*Z i)=c*(δ*Z i) by grind only]
  exact bound (by grind) (v i b)

theorem finite_size (r:Mode V K) (s:List V):∃c:K,0<c ∧ Size s r c:=by
  induction s with
  | nil=>exact ⟨1,by grind,by simp [Size]⟩
  | cons i s ih=>
    obtain ⟨c,a,b⟩:=ih
    have u:=Burst.mag_nonneg (r.u i)
    have v:=Burst.mag_nonneg (r.v i)
    refine ⟨c+rad (r.u i)+rad (r.v i),by grind,?_⟩
    intro j h
    rw [←rad_box,←rad_box]
    rcases List.mem_cons.mp h with rfl|m
    · grind only
    have w:=b j m
    rw [←rad_box,←rad_box] at w
    grind only

end Hull
end Ridge
end
end Aperture101.Motion
