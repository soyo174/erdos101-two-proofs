import ApertureHullClosed101
/- Uniform mixed correction at fixed slot count. No bound is claimed as the incidence pattern changes. -/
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

def Retry (s:List V) (t:List (Quad V)) (X X' Y':V→K) (W':Quad V→K×K)
    (δ θ:K):Prop:=
  ∀r,Fits t X W' r→Size s r 1→∃h Z,Rep t X X' Y' h Z ∧
    Size s (reset r h 1) θ ∧ ∀i∈s,Box (θ*θ) (δ*Z i)

def Test (s:List V) (t:List (Quad V)) (X Y:V→K) (δ θ:K):Prop:=
  ∀X' Y' W',Chart s t X' Y' W'→Size s (move X Y X' Y') δ→Retry s t X X' Y' W' δ θ

theorem every (s:List V) (q:Nat→V→Prop) (m:∀i∈s,free.p (fun n=>q n i)):
    free.p (fun n=>∀i∈s,q n i):=by
  induction s with
  | nil=>exact free.all (by simp)
  | cons i l ih=>
    apply free.more (free.both (m i (by simp)) (ih (fun j b=>m j (List.mem_cons_of_mem i b))))
    intro n h j g
    rcases List.mem_cons.mp g with rfl|u
    · exact h.1
    exact h.2 j u

theorem tiny_self (cp:Supremum K) (b:∀n,Box (tiny K n) (C₀ n-x)):
    Follows free C₀ x:=by
  intro d p
  apply free.more (tiny_follows (A:=free) cp d p)
  intro n h
  have:=b n
  unfold Box at *
  grind

theorem soon (q:Follows free C₀ x) (p:Follows free D₀ x) (w:0<θ):
    free.p (fun n=>Box θ (C₀ n-1*D₀ n)):=by
  have h:=q.sub p
  rw [show x-x=0 by grind] at h
  apply free.more (h θ w)
  intro n m
  unfold Box at *
  grind

theorem near_tilt (q:Follows free C₀ x) (u z:K):
    Follows free (fun n=>u+(C₀ n-x)*z) u:=by
  have l:=sum_limit (Follows.fixed free u) ((q.sub (Follows.fixed free x)).prod (Follows.fixed free z))
  rwa [show u+(x-x)*z=u by grind] at l

theorem retry_limit (cp:Supremum K) (h:Chart s t X Y W) (p:Full t X Y W)
    (g:∀n,Chart s t (XX n) (YY n) (WW n))
    (z:∀n,Size s (move X Y (XX n) (YY n)) (tiny K n))
    (u:∀n,Fits t X (WW n) (rr n)) (v:∀n,Size s (rr n) 1)
    (k:0<θ):
    ∃n,∃j Z,Rep t X (XX n) (YY n) j Z ∧
      Size s (reset (rr n) j 1) θ ∧ ∀i∈s,Box (θ*θ) (tiny K n*Z i):=by
  have f:∀i∈s,Follows free (fun n=>XX n i) (X i) ∧ Follows free (fun n=>YY n i) (Y i):=
    fun i m=>⟨tiny_self cp (fun n=>(z n i m).1),tiny_self cp (fun n=>(z n i m).2)⟩
  let r:Mode V K:=⟨fun i=>read (fun n=>(rr n).u i),fun i=>read (fun n=>(rr n).v i)⟩
  have q:∀i∈s,Follows free (fun n=>(rr n).u i) (r.u i) ∧
      Follows free (fun n=>(rr n).v i) (r.v i):=
    fun i m=>⟨reads cp (free.all (fun n=>(v n i m).1)),reads cp (free.all (fun n=>(v n i m).2))⟩
  have j:=mixed_limit h (fun _ m=>slope_limit h g f m) u q
  obtain ⟨Z,z₀⟩:=p r j
  let d:=fun n=>tilt X Y (XX n) (YY n) r Z
  have h₁:free.p (fun n=>Size s (reset (rr n) (d n) 1) θ):=by
    apply every s
    intro i m
    exact free.both (soon (q i m).1 (near_tilt (f i m).1 _ _) k)
      (soon (q i m).2 (near_tilt (f i m).2 _ _) k)
  have h₂:free.p (fun n=>∀i∈s,Box (θ*θ) (tiny K n*Z i)):=by
    apply every
    intro i _
    have a:=(tiny_follows (A:=free) cp).prod (Follows.fixed free (Z i))
    apply free.more (a (θ*θ) (OrderedRing.mul_pos k k))
    intro n b
    unfold Box at *
    grind
  obtain ⟨n,m,u₀⟩:=Ultra.exists_at (free.both h₁ h₂)
  exact ⟨n,d n,Z,z₀.adjust _ _,m,u₀⟩

theorem step (cp:Supremum K) (h:Chart s t X Y W) (p:Full t X Y W) (k:0<θ):
    ∃δ:K,0<δ ∧ Test s t X Y δ θ:=by
  apply Classical.byContradiction
  intro no
  have m:∀n,∃X' Y' W',∃r:Mode V K,Chart s t X' Y' W' ∧
      Size s (move X Y X' Y') (tiny K n) ∧ Fits t X W' r ∧ Size s r 1 ∧
      ¬∃j Z,Rep t X X' Y' j Z ∧ Size s (reset r j 1) θ ∧ ∀i∈s,Box (θ*θ) (tiny K n*Z i):=by
    intro n
    apply Classical.byContradiction
    intro e
    refine no ⟨tiny K n,tiny_pos _ _,?_⟩
    intro x y w g v r a b
    exact Classical.byContradiction (fun q=>e ⟨x,y,w,r,g,v,a,b,q⟩)
  let X':=fun n=>choose (m n)
  let Y':=fun n=>choose (choose_spec (m n))
  let W':=fun n=>choose (choose_spec (choose_spec (m n)))
  let rr:=fun n=>choose (choose_spec (choose_spec (choose_spec (m n))))
  have d:=fun n=>choose_spec (choose_spec (choose_spec (choose_spec (m n))))
  obtain ⟨n,l⟩:=retry_limit (XX:=X') (YY:=Y') (WW:=W') (rr:=rr) cp h p
    (fun n=>(d n).1) (fun n=>(d n).2.1) (fun n=>(d n).2.2.1) (fun n=>(d n).2.2.2.1) k
  exact (d n).2.2.2.2 l

end Hull
end Ridge
end
end Aperture101.Motion
