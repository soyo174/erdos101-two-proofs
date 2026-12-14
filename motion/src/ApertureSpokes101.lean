import ApertureReshape101
/- Simultaneous concentration of the coefficients of finitely many lifts without a precision-dependent density penalty. -/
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

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {s:List V} {D N B J:Nat} {R δ ε:K} {H:Signal K}
open Array101.Rill (Rescue kit spare inclined)

open Array101.Hol
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
open Net (dots)
variable {P:Nat→K×K→Jet K} {a':Role} {I₀ q d₀:Nat} {η:K}

open Array101.Spur (Mesh weave bound)
open Array101.Hol.Physical (sides)
variable {I J₀:Nat} {F:Role→List (Quad V)} {U:V→Jet K}
  {t₁:List (Quad V)} {cp:Supremum K}

open Dial (roster all_names)

variable {b':Board V K} {d':Nat} {F₀:List (Meter (List (K×K)) K)}

variable {M:Nat→Board V K} {E:Nat→Quad V}
open Array101.Pearl (trace xfield yfield from_two)

open Array101.Wave (Strong Lift Normed force full slice strong)
open Net (rad)
variable {c₁ d₁:Quad V→K} {z₁:V→K} {L:K}


open Array101.Wave (Safe slide pick_small)
open Day (local_pair cost OrderedFieldView)
open Net (Shines)
variable {ι:Type} {ℓ:List ι} {U':List V} {σ τ:Quad V→ι→K} {Y':V→ι→K}

def salary (D:Nat):Nat→Nat
 | 0=>D
 | n+1=>salary (Day.cost D) n

theorem salary_pos (h:0<D) (n:Nat) : 0<salary D n:=by
  induction n generalizing D with
  | zero=>exact h
  | succ n ih=>exact ih (Day.cost_pos h)

structure ArrayLift (t:List (Quad V)) (x:V→K) (ℓ:List ι) (Y:V→ι→K)
    (σ τ:Quad V→ι→K) (L:K):Prop where
  lines:∀i∈ℓ,Lift t x (fun p=>Y p i) (fun e=>σ e i) (fun e=>τ e i)
  sizes:∀i∈ℓ,∀e∈t, Box L (σ e i) ∧ Box L (τ e i)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ArrayLift.shorten {ℓ':List ι} (f:ArrayLift t g ℓ Y' σ τ L)
    (u:t₁⊆t) (b:ℓ'⊆ℓ):ArrayLift t₁ g ℓ' Y' σ τ L:=
  ⟨fun _ i _ e=>f.lines _ (b i) _ (u e),fun _ i _ e=>f.sizes _ (b i) _ (u e)⟩

def FixedSpan (t:List (Quad V)) (ℓ:List ι) (σ τ:Quad V→ι→K) (L ε:K) (a b:ι→K) :=
  ∀i∈ℓ, Box L (a i) ∧ Box L (b i) ∧ ∀e∈t, Box ε (σ e i-a i) ∧ Box ε (τ e i-b i)

theorem center_narrow (cg:Cages V K) (cp:Supremum K) (D J:Nat) (hd:0<D) (ep:0<ε)
    (L:K) (ℓ:List ι) :
    ∃b:Nat,∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K} {R:K}
       {Y:V→ι→K} {σ τ:Quad V→ι→K},
       Raw s t x y W R→s.length^2≤D*t.length→b≤s.length→ArrayLift t x ℓ Y σ τ L→
       ∃u:List V,∃l:List (Quad V),u.Sublist s ∧ l.Sublist t ∧ Raw u l x y W R ∧
        J≤u.length ∧ u.length^2≤salary D ℓ.length*l.length ∧
        ∃a b:ι→K,FixedSpan l ℓ σ τ L ε a b:=by
  induction ℓ generalizing D with
  | nil=>
    refine ⟨J,?_⟩
    intro s t x y W R Y σ τ r n j _
    exact ⟨_,_,List.Sublist.refl _,List.Sublist.refl _,r,j,n,fun _=>0,fun _=>0,
      fun i h=>by simp at h⟩
  | cons i ℓ ih=>
    obtain ⟨m,h⟩:=ih _ (Day.cost_pos hd)
    obtain ⟨b,k⟩:=trim_lift cg cp D m hd ep L
    refine ⟨b,?_⟩
    intro s t x y W R Y σ τ r n l g
    obtain ⟨u,v,a,j,o,z,p,w,y',z₁,z₂,cl⟩:=k r n l (g.lines i (List.mem_cons_self ..))
      (g.sizes i (List.mem_cons_self ..))
    obtain ⟨u',v',a',j',o',z',p',w',y'',rest⟩:=h o p z (g.shorten j.subset
      (fun _ d=>List.mem_cons_of_mem i d))
    refine ⟨_,_,a'.trans a,j'.trans j,o',z',p',fun k=>if k=i then w else w' k,
      fun k=>if k=i then y' else y'' k,?_⟩
    intro b t
    by_cases h:b=i
    · subst b
      simp only
      exact ⟨z₁,z₂,fun _ m=>cl _ (j'.subset m)⟩
    simp only [if_neg h]
    exact rest b ((List.mem_cons.mp t).resolve_left h)

end
end Aperture101.Motion
