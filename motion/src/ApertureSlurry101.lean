import ApertureCleat101
/- Simultaneous narrowness for an arbitrary finite list of approximate scalar lifts. Density loss independent of requested precision. -/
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

variable {W₀:Quad V→K×K} {U₀ V₀:V→K} {ρ:K} {H:Nat}
  {p q:Nat→V} {E L₀:Nat→List (Quad V)} {e f:Nat→Quad V} {o i₀ j₀:Role}
variable {A:Album V K}
variable {r:Tests V K}
open Array101.Reed (tuple debit short)
variable {M:Motor K} {α β γ:K} {ξ:Fin 7→K}

open Array101.Ripple (Near)
open Array101.Reed (bounded above)

open Atrium
variable {q₀:Nat} {Y₁:V→Fin (q₀+1+1)→K}
  {σ₁ τ₁:Quad V→Fin (q₀+1+1)→K}
  {f₁:Fin (q₀+1+1)→K}

variable {A₁:List (Rail K)} {s₀:K} {r₀:K} {κ₁:Bool}
  {l₀:List (K×K)} {Z₀:V→List K} {C₀:Quad V→List (K×K)}
open Array101.Reed (low product low_widen motorBound brim brim_pos)
open Array101.Wave (rad_add)
open Burst (mag_nonneg)
open Array101.Ripple (raised surge)

variable {P:Prism V K q₀}

namespace Slurry
open Array101.Reed (wide grid tax tax_pos diam blank printed)
open Array101.Ripple (Soft)
open Burst (mag_mul)
variable {ℓ ℓ':List ι} {Y₂:V→ι→K} {σ₂ τ₂:Quad V→ι→K} {ϑ μ:K} {Γ:Nat}

structure Family (t:List (Quad V)) (x:V→K) (ℓ:List ι) (Y:V→ι→K)
    (σ τ:Quad V→ι→K) (L δ:K):Prop where
  lines:∀i∈ℓ,Soft t x (fun p=>Y p i) (fun e=>(σ e i,τ e i)) δ
  sizes:∀i∈ℓ,∀e∈t, Box L (σ e i) ∧ Box L (τ e i)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem Family.shorten (f:Family t X ℓ Y₂ σ₂ τ₂ L δ)
    (u:l₁⊆t) (b:ℓ'⊆ℓ):Family l₁ X ℓ' Y₂ σ₂ τ₂ L δ:=
  ⟨fun _ i _ e=>f.lines _ (b i) _ (u e),fun _ i _ e=>f.sizes _ (b i) _ (u e)⟩

theorem Family.widen (f:Family t X ℓ Y₂ σ₂ τ₂ L δ) (h:δ≤ε):
    Family t X ℓ Y₂ σ₂ τ₂ L ε:=
  ⟨fun i m=>(f.lines i m).widen h,f.sizes⟩

def tolls (D B:Nat):Nat→Nat
  | 0=>D
  | n+1=>tolls (tax D B) B n

theorem narrow (cp:Supremum K) (wb:wide R<(B:K)) (D J:Nat) (ep:0<ε)
    (L:K) (ℓ:List ι) :
    ∃b:Nat,∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K}
       {Y:V→ι→K} {σ τ:Quad V→ι→K},
       Raw s t x y W R→s.length^2≤D*t.length→b≤s.length→Family t x ℓ Y σ τ L ε→
       ∃u:List V,∃l:List (Quad V),u.Sublist s ∧ l.Sublist t ∧ Raw u l x y W R ∧
        J≤u.length ∧ u.length^2≤tolls D B ℓ.length*l.length ∧
        ∀i∈ℓ,diam l (fun e=>(σ e i,τ e i)) ((ε+ε)+(ε+ε)):=by
  induction ℓ generalizing D with
  | nil=>
    refine ⟨J,?_⟩
    intro s t x y W Y σ τ r n j _
    exact ⟨_,_,List.Sublist.refl _,List.Sublist.refl _,r,j,n,fun i h=>by simp at h⟩
  | cons i ℓ ih=>
    obtain ⟨m,h⟩:=ih (tax D B)
    obtain ⟨b,_,k⟩:=grid (V:=V) cp wb (show 0<ε+ε by grind) L m D
    refine ⟨b,?_⟩
    intro s t x y W Y σ τ r n l g
    obtain ⟨u,a,v,j,o,z,p,cl⟩:=k (S:=fun e=>(σ e i,τ e i)) r l n (g.sizes i (List.mem_cons_self ..))
      (g.lines i (List.mem_cons_self ..)).align
    obtain ⟨u',v',a',j',o',z',p',rest⟩:=h o p z (g.shorten j.subset
      (fun _ d=>List.mem_cons_of_mem i d))
    refine ⟨_,_,a'.trans a,j'.trans j,o',z',p',?_⟩
    intro b t
    rcases List.mem_cons.mp t with rfl|m
    · exact fun e v f w=>cl e (j'.subset v) f (j'.subset w)
    exact rest b m

end Slurry
end Ridge
end
end Aperture101.Motion
