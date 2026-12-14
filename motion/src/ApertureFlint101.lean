import ApertureHatch101
/- Secant transport off the physical data and into a chosen affine envelope. -/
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

variable {F':ViewTest ι K} {p q:ι→K} {fn:(ι→K)→K} {grd:(ι→K)→(ι→K)→K}
    {Q:Nat} {o:Role} {β:ι→K} {a₁ b₁:Nat→ι→K} {u₁:Nat→K}

open Array101.Harp (Frame Linear toll toll_pos)
open Array101.Abel (charge selected)
open Net (rad_box)
open Burst (mag_mul mag_nonneg)
variable {Y₀:V→Fin (m+1)→K} {σ₀ τ₀:Quad V→Fin (m+1)→K} {j':Role}
  {q₀:Fin (m+1)→K} {f₀:(Fin (m+1)→K)→K} {G₀:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ:Type} {f₂:(ι→K)→(κ→K)→K} {P₂:Nat→ι→K} {Q₂:Nat→κ→K}
  {a₂:ι→K} {b₂:κ→K} {p₀:Fin (m+1)→K} {f₁:(ι→K)→(Fin (m+1)→K)→K}
  {Φ:(ι→K)→Prop} {o₀:Role} {x₀ y₀:K}

variable {f₃ g₃:(ι→K)→K} {g₂:(ι→K)→(κ→K)→K}
    {ψ:(Fin (m+1)→K)→(Fin (m+1)→K)→K}

variable {κ':Type} {sk:(Fin m×Bool→K)→K} {Y₁ Y₂:Fin (m+1)→K}

variable {A₂:Trio→(ι→K)→K} {H₂:Trio→(Fin m×Bool→K)→K} {j₂:Trio} {c₂:Trio→K} {b₀:Role→K}

variable {f₄ g₄:ChartCoef K} {ℓ₀:List (Fin m×Bool)} {ℓ₂:List (ι⊕Role)}
  {v₀:Nat→(ι→K)→K}

variable {F₁:(Fin m→K)→K} {x₁ y₁:Fin m→K} {q₁:Nat}

variable {p₁:(Register (Fin m)→K)→K} {C₁ D₁:Quad V→Fin m→K}
  {Ξ:(Fin m→K)→Prop} {Z₁:V→Fin q₁→K} {ell₁ μ₁:Fin q₁→K}
  {Y₃:Fin (m+1)→K} {w₁:Fin q₁→(Fin (m+1)→K)→K}

variable {C₂ D₂:Quad V→Fin q₁→K} {p₂:(Register (Fin q₁)→K)→K}
    {U₂:Register (Fin m)→K} {e₂:Quad V}

open Sundial (Grad stays approaching)
variable {a₃ b₃:Fin q₁} {P₃ Q₃ R₃:(Fin q₁→K)→K} {O₃ P₄ Q₄:Fin q₁→K}
  {U₃ V₃ T₃:(Fin q₁→K)→(Fin q₁→K)→K}
  {L₀:List ((Fin q₁→K)→K)}

variable {F₃ G₃ H₃:(ι→K)→K} {O₄ X₄ Z₄:ι→K} {b₄:ι}
    {S₃ T₄:V→K}
open Array101.Harp (Scalar)

section algebra
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def sight (i:ι) (o p:ι→K) :ι→K:=fun j=>(p i-o i)⁻¹*(p j-o j)
def offsetView (i:ι) (o p:ι→K):ι→K:=fun j=>o j-o i*sight i o p j

theorem sight_rows (a:affineRows g s Z₁ (O₃ a₃) 1 O₃) (b:affineRows g s Z₁ (P₄ a₃) 1 P₄)
    (h:P₄ a₃≠O₃ a₃):
    affineRows g s Z₁ 1 0 (sight a₃ O₃ P₄) ∧
    affineRows g s Z₁ 0 1 (offsetView a₃ O₃ P₄):=by
  have j:affineRows g s Z₁ 1 0 (sight a₃ O₃ P₄):=by
    intro f u c d l
    have eq (p:Fin q₁→K) (t:K):f (fun i=>t*p i)=t*f p:=by
      have h:=u (fun _=>0) p t
      rw [u.zero,show (fun i=>0+t*p i)=(fun i=>t*p i) by funext;grind] at h
      grind
    unfold sight
    rw [eq (fun i=>P₄ i-O₃ i),minus_linear u,b f u c d l,a f u c d l]
    have z:=Field.mul_inv_cancel (show P₄ a₃-O₃ a₃≠0 by grind)
    grind
  refine ⟨j,?_⟩
  intro f u c d l
  rw [show offsetView a₃ O₃ P₄=(fun i=>O₃ i+(0-O₃ a₃)*sight a₃ O₃ P₄ i)
    by funext;unfold offsetView;grind,u,a f u c d l,j f u c d l]
  grind

theorem sight_at (h:X₄ b₄≠O₄ b₄) (t:K):
    stroke (sight b₄ O₄ X₄) (offsetView b₄ O₄ X₄) (O₄ b₄+t*(X₄ b₄-O₄ b₄))=
    inline O₄ X₄ t:=by
  funext i
  have z:=Field.mul_inv_cancel (show X₄ b₄-O₄ b₄≠0 by grind)
  unfold stroke offsetView sight inline
  grind

theorem cut_three (nz:a≠b) (j:x≠0) (k:y≠0)
    (p:e=x*u) (q:i=y*v)
    (l:e*y*z*(b-(a+c*(b-a)))+i*z*x*(a+c*(b-a)-a)+d*x*y*(a-b)=0):
    d=z*(u+c*(v-u)):=by
  have f:(a-b)*x*y*(d-z*(u+c*(v-u)))=0:=by rw [p,q] at l;grind
  grind

def EntireSweep (b:Fin q₁) (x:V→K) (s:List V) (Z:V→Fin q₁→K)
    (P Q H:(Fin q₁→K)→K):Prop:=
  ∀u v:Fin q₁→K,affineRows x s Z 1 0 u→affineRows x s Z 0 1 v→
  ∀r l m:K,compass P Q H (u b) (stroke u v r) (stroke u v l) (stroke u v m) r l m=0

def normalAt (P Q H:(ι→K)→K) (m:K) (p:ι→K):K:=atlasVal Q H p-m*atlasVal P H p

theorem EntireSweep.secant (sw:EntireSweep b₃ g s Z₁ P₃ Q₃ R₃)
    (a:affineRows g s Z₁ (O₃ a₃) 1 O₃) (b:affineRows g s Z₁ (P₄ a₃) 1 P₄)
    (h:P₄ a₃≠O₃ a₃) (ro:R₃ O₃≠0) (rp:R₃ P₄≠0)
    (m:sight a₃ O₃ P₄ b₃=d) (t:K):
    Q₃ (inline O₃ P₄ t)-d*P₃ (inline O₃ P₄ t)=R₃ (inline O₃ P₄ t)*
     (normalAt P₃ Q₃ R₃ d O₃+t*(normalAt P₃ Q₃ R₃ d P₄-normalAt P₃ Q₃ R₃ d O₃)):=by
  obtain ⟨u,v⟩:=sight_rows a b h
  have e:=sw _ _ u v (O₃ a₃) (P₄ a₃) (O₃ a₃+t*(P₄ a₃-O₃ a₃))
  have j:=sight_at h 0
  have l:=sight_at h 1
  rw [Semiring.zero_mul,Semiring.add_zero,show inline O₃ P₄ 0=O₃ by funext;unfold inline;grind] at j
  rw [show O₃ a₃+1*(P₄ a₃-O₃ a₃)=P₄ a₃ by grind,
     show inline O₃ P₄ 1=P₄ by funext;unfold inline;grind] at l
  rw [m,j,l,sight_at h] at e
  exact cut_three (Ne.symm h) ro rp (canon_eq (G₃:=Q₃) (F₃:=P₃) (d:=d) ro rfl)
    (canon_eq (G₃:=Q₃) (F₃:=P₃) (d:=d) rp rfl) e

end algebra

theorem Paint.gradient_in (v:Paint n fn grd) (o p:ι→K):
    Grad free (fun t=>fn (inline o p t)) 0 (grd o (fun i=>p i-o i)):=by
  have h:=v.along_grad (fun i=>p i-o i) o 0
  rw [show stroke (fun i=>p i-o i) o 0=o by funext;unfold stroke;grind,
      show (fun t=>fn (stroke (fun i=>p i-o i) o t))=(fun t=>fn (inline o p t))
      by funext t;congr 1;funext;unfold stroke inline;grind] at h
  exact h

def affinePart (P H:(ι→K)→K) (U T:(ι→K)→(ι→K)→K) (o p:ι→K):K:=
  atlasVal P H o+(U o (fun i=>p i-o i)-T o (fun i=>p i-o i)*atlasVal P H o)*(H o)⁻¹

theorem EntireSweep.residue (cp:Supremum K) (sw:EntireSweep b₃ g s Z₁ P₃ Q₃ R₃)
    (a:affineRows g s Z₁ (O₃ a₃) 1 O₃) (b:affineRows g s Z₁ (P₄ a₃) 1 P₄)
    (h:P₄ a₃≠O₃ a₃) (ro:R₃ O₃≠0) (rp:R₃ P₄≠0)
    (m:sight a₃ O₃ P₄ b₃=d) (p:Paint n P₃ U₃) (q:Paint n Q₃ V₃) (r:Paint n R₃ T₃):
    atlasVal Q₃ R₃ P₄-affinePart Q₃ R₃ V₃ T₃ O₃ P₄ =
      d*(atlasVal P₃ R₃ P₄-affinePart P₃ R₃ U₃ T₃ O₃ P₄):=by
  let N:=normalAt P₃ Q₃ R₃ d
  have eq:(fun t=>Q₃ (inline O₃ P₄ t)-d*P₃ (inline O₃ P₄ t))=
      (fun t=>R₃ (inline O₃ P₄ t)*(N O₃+t*(N P₄-N O₃))):=
    funext (sw.secant a b h ro rp m)
  have l:=(q.gradient_in O₃ P₄).sub ((Grad.constants free 0 d).prod (p.gradient_in O₃ P₄))
  have v:=(r.gradient_in O₃ P₄).prod ((Grad.constants free 0 (N O₃)).add
    ((Grad.identity free 0).prod (Grad.constants free 0 (N P₄-N O₃))))
  rw [eq] at l
  have c:=l.unique v cp
  rw [show inline O₃ P₄ 0=O₃ by funext;unfold inline;grind] at c
  unfold N normalAt at c
  have z:=Field.mul_inv_cancel ro
  unfold affinePart
  grind

end
end Aperture101.Motion
