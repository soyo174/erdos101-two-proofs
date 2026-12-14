import ApertureAlabaster101
/- A visible velocity component with nontrivial radial multiplier still defines a nonzero scalar test. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
variable {k:Nat} {t:List (Quad V)} {g h:V→K} {w':Quad V→K×K} {e':Quad V} {i':Role}

variable {A:Ultra} {X Y:Nat→V→K} {Z:Nat→Quad V→K×K}
open Glint
open Array101.OrderCut hiding pick
open CapVal101 CapViewAD101

variable
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Array101.Bird (Travel still)
open Array101.Wave (Strong)
variable {t₁:List (Quad V)} {D₀:Diff T} {J₀:Nat} {M:Motor K}

variable {ι:Type} {Z X Y T₁:(ι→K)→K} {c₁:Nat→(ι→K)→K}
  {j₁:Nat} {f:ChartCoef K}

theorem Tint.fiber (h:∀i<n,Tint m (c₁ i)) (g:Tint k Z):
    Tint (m+n*k) (fun a=>stripe n (fun i=>c₁ i a) (Z a)):=by
  induction n generalizing c₁ with
  | zero =>
    simp only [stripe]
    exact Tint.lit 0
  | succ n ih =>
    have prev:=ih (c₁:=fun i=>c₁ (i+1)) (fun i r=>h _ (by omega))
    rw [Nat.succ_mul,←Nat.add_assoc]
    simp only [stripe]
    exact Tint.sum ((h 0 (by omega)).raise (by omega)) (Tint.mul prev g)

theorem Tint.triplet (f:ChartCoef K) (n:Nat) (a:Tint k Z) (b:Tint k X) (c:Tint k Y):
    Tint (0+n*k+n*k+n*k) (fun r=>script n f [Z r,X r,Y r]):=by
  simp only [script]
  refine Tint.fiber (c₁:=fun i r=>stripe n (fun j=>stripe n (fun l=>f [i,j,l]) (Y r)) (X r)) ?_ a
  intro i _
  refine Tint.fiber (c₁:=fun j r=>stripe n (fun l=>f [i,j,l]) (Y r)) ?_ b
  intro j _
  exact Tint.fiber (c₁:=fun l _=>f [i,j,l]) (fun _ _=>Tint.lit _) c

def rayComponent (u a b i j v c x y t z:K):=u+a*x+b*y+(i*x+j*y)*t+(v+c*t)*z

theorem Tint.axis_test (u a b i j v c:K) (h:Tint 2 X) (g:Tint 2 Y)
    (l:Tint 2 T₁) (r:Tint 2 Z):Tint 4
    (fun q=>rayComponent u a b i j v c (X q) (Y q) (T₁ q) (Z q)):=by
  have e:=Tint.sum (Tint.sum (Tint.lit u) (h.scale a)) (g.scale b)
  exact Tint.sum (Tint.sum (e.raise (by decide))
    ((Tint.sum (h.scale i) (g.scale j)).mul l))
    ((Tint.sum (Tint.lit v) (l.scale c)).mul r)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem stripe_open {co:Nat→K} (j:j₁<n) (e:co j₁≠0) (h:v≠0 ∨ c≠0):
    ∃x:K,stripe n co x≠0 ∧ v+c*x≠0:=by
  obtain ⟨l,_,p⟩:=few_roots (u₀:=co) ⟨j₁,j,e⟩
  obtain ⟨a,_,r,_⟩:=extreme id l
  have f:∀x:K,a<x→stripe n co x≠0:=by
    intro x u q
    have i:=r _ (p _ q)
    simp only [id,Box] at i
    grind
  by_cases t:v+c*(a+1)≠0
  · exact ⟨a+1,f _ (by grind),t⟩
  exact ⟨a+2,f _ (by grind),by grind⟩

theorem axis_alive (u a b i j:K) (t:K→K→K) (t':∀x y,t x y=x ∨ t x y=y)
    (e:∃r∈ilist n 3,f r≠0) (h:v≠0 ∨ c≠0):
    ∃x y z:K, script n f [rayComponent u a b i j v c x y (t x y) z,x,y]≠0:=by
  obtain ⟨k,h₁,q⟩:=e
  obtain ⟨l,q₁,k₁,h₂,rfl⟩:=in_ilist.mp h₁
  obtain ⟨r,q₂,k₂,h₃,rfl⟩:=in_ilist.mp h₂
  obtain ⟨s,q₃,k₃,h₄,rfl⟩:=in_ilist.mp h₃
  rw [List.mem_singleton.mp h₄] at q
  obtain ⟨y,u₁,ny⟩:=stripe_open (co:=fun d=>f [l,r,d]) q₃ q h
  obtain ⟨x,u₂,nx⟩:=stripe_open (co:=fun i=>stripe n (fun d=>f [l,i,d]) y) q₂ u₁ h
  obtain ⟨z,u₃⟩:=nonzero_stripe (c₀:=fun i=>stripe n (fun e=>stripe n (fun d=>f [i,e,d]) y) x) q₁ u₂
  have nt:v+c*t x y≠0:=by rcases t' x y with l'|l' <;> rw [l'] <;> assumption
  let w:=(z-(u+a*x+b*y+(i*x+j*y)*t x y))*(v+c*t x y)⁻¹
  refine ⟨x,y,w,?_⟩
  have ef:rayComponent u a b i j v c x y (t x y) w=z:=by unfold rayComponent w; grind
  rw [ef]
  exact u₃

end
end Aperture101.Motion
