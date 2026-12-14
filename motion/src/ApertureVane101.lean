import ApertureCrane101
/- Exact lower bound on the number of quadratic control labels. Uniform over every scalar frame and its rank. -/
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

open Array101.Reed (plus diff linked)
variable {C B₀ E₀ A₀:K} {L₁ L₂ L₃:List K} {z₁ z₂ z₃:V→K}
  {Z:V→Fin (q₀+1+1+1)→K} {σ τ:Quad V→Fin (q₀+1+1+1)→K}

variable {G₀:V→List K} {w₁ w₂ w₃:List K} {A₂:V→Fin q₀→K} {σ₃ τ₃:Quad V→Fin q₀→K}
  {A₃:Quad V→K×K} {B₁ B₂:K}

variable {Ω:(V→K)→Prop} {φ:Nat→K→K} {rate₀:Nat→K}

namespace Panels
open Array101.Harp (Key Scalar)
open Array101.Quill (Quadric)

section
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def ribs (x:V→K) (A:V→Fin q₀→K):List (V→K):=
  x::(List.finRange q₀).map fun j p=>A p j

def tipMap (m:Nat):List ((Register (Fin m)→K)→K):=
  (fun p=>p (.inr none))::(List.finRange m).map fun j p=>
    p (.inl (j,true))*p (.inr none)+p (.inl (j,false))

theorem painted_tip (m:Nat):∀f∈tipMap (K:=K) m,Tint 2 f:=by
  intro f h
  rcases List.mem_cons.mp h with rfl|a
  · exact (Tint.coord _).raise (by decide)
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp a
  exact ((Tint.coord _).mul (Tint.coord _)).sum ((Tint.coord _).raise (by decide))

theorem scalar_ribs (j:stacked t X A₂ σ₃ τ₃):∀f∈ribs X A₂, Scalar t X f:=by
  intro f h
  rcases List.mem_cons.mp h with rfl|a
  · exact xcol
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp a
  exact ⟨_,_,j i⟩

theorem at_rib (j:stacked t X A₂ σ₃ τ₃) (h:e₁∈t):
    atPoint (tipMap q₀) (audit 0 X σ₃ τ₃ e₁)=atPoint (ribs X A₂) e₁.a:=by
  simp only [atPoint,tipMap,ribs,List.map_cons,List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro a _
  exact (j a _ h .A).symm

theorem sweep (l:List K) (h:l.length=q₀+1):
    ∃p:Register (Fin q₀)→K,atPoint (tipMap q₀) p=l:=by
  cases l with
  | nil=>simp at h
  | cons x l=>
    have len:l.length=q₀:=by simpa using h
    subst q₀
    refine ⟨rack3 (fun _=>0) (fun j=>l.get j) x 0 0,?_⟩
    simp only [atPoint,tipMap,List.map_cons,List.map_map,Function.comp_def,rack3]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h j
      simp;grind
end

theorem lower (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (rp:0≤R) (jp:0<J) (dp:0<D):
    ∃N:Nat,0<N ∧ ∀{s:List V} {t:List (Quad V)} {x y:V→K} {W:Quad V→K×K},
      N≤s.length→Raw s t x y W R→Strong s t J→s.length^2≤D*t.length→
      ∀{q:Nat} {Z:V→Fin q→K} {C E:Quad V→Fin q→K} {F:List V},
      stacked t x Z C E→firmRows x s Z→Key (Quadric t x) s F→
      (q+2)*(q+3) ≤ 2*F.length:=by
  obtain ⟨N,p,f⟩:=verified_rows law cg bar cp rp jp dp 0 4
  refine ⟨N,p,?_⟩
  intro s t x y W sz r g d n Z C E F a b u
  have v:=f sz r g a b
  rw [←twice_faces (n+1)]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_not_gt
  intro sm
  obtain ⟨w,z,m⟩:=collapse (fun i=>walls (atPoint (ribs x Z) i))
    (fun i=>by rw [walls_length]; simp [atPoint,ribs]) sm
  have e:=u _ (tiled w (scalar_ribs a)) m
  have j:∃p,tile (tipMap n) w p ≠ 0:=by
    apply Classical.byContradiction
    intro y
    have h:=walls_span w (n+1) (fun l hl=>by
      obtain ⟨p,rfl⟩:=sweep l hl
      exact Classical.byContradiction (fun c=>y ⟨p,c⟩))
    exact False.elim (by grind)
  have k:=v _ (tint_tile w (painted_tip n)) j
  have a₀:count t (fun j=>tile (tipMap n) w (audit 0 x C E j)=0)=t.length:=by
    unfold count
    rw [List.filter_eq_self.mpr]
    intro i hi
    simp only [decide_eq_true_eq,tile,at_rib a hi]
    exact e i.a (r.gr.g.vertices _ hi).1
  rw [a₀] at k;omega

end Panels
end Slurry
end Ridge
end
end Aperture101.Motion
