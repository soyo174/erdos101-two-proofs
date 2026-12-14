import ApertureArch101
/- Linear mixtures in the four-column slope/intercept envelope. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Mast
variable {D P:Pen K} {o p q h:Role}

open Census Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {R:K}

open Array101.Wave (Strong Lift link)
open Array101.Harp (Linear)
variable {σ:List V} {E H:List (Quad V)} {X Y U₁ U₂:V→K} {W:Quad V→K×K}
 {δ α β:K} {ν:Quad V→K} {e₀:Quad V} {p₀:V} {J:Nat}

variable {Z:V→Fin 4→K} {C T₄:Quad V→Fin 4→K} {P Q L:V→K}
  {p q ℓ ρ ξ μ:Fin 4→K} {f:ChartCoef K} {B:Nat} {ζ η:Quad V→K}

def packet (x y z w:K) (j:Fin 4):K:=if j=0 then x else if j=1 then y else if j=2 then z else w

omit [Field K] in
theorem packet_ext (p:Fin 4→K):packet (p 0) (p 1) (p 2) (p 3)=p:=by
  funext j
  have e:j=0 ∨ j=1 ∨ j=2 ∨ j=3:=by omega
  rcases e with rfl|rfl|rfl|rfl <;> rfl

def all_points (σ:List V) (X Y:V→K) (Z:V→Fin 4→K):Prop:=
  ∀j:Fin 4,planar σ X Y (fun i=>Z i j)

theorem affine_add (p₁:affineRows X σ Z a b p) (q₁:affineRows X σ Z 0 0 q) (t:K):
    affineRows X σ Z a b (fun i=>p i+t*q i):=by
  intro f l k m w
  rw [l,p₁ f l k m w,q₁ f l k m w]
  grind

theorem unit_axis (p₁:affineRows X σ Z a b p) (q₁:affineRows X σ Z a b q)
    (n:p 0≠q 0):
    ∃ℓ:Fin 4→K,affineRows X σ Z 0 0 ℓ ∧ ℓ 0=1:=by
  refine ⟨fun i=>(p 0-q 0)⁻¹*(p i-q i),?_,?_⟩
  · intro f l k m w
    rw [l.scale,minus_linear l,p₁ f l k m w,q₁ f l k m w]
    grind
  have g:=Field.mul_inv_cancel (show p 0-q 0≠0 by grind)
  grind

theorem arbitrary_head (p₁:affineRows X σ Z a b p) (q₁:affineRows X σ Z 0 0 q) (n:q 0=1)
    (t:K):∃ρ:Fin 4→K,affineRows X σ Z a b ρ ∧ ρ 0=t:=by
  refine ⟨_,affine_add p₁ q₁ (t-p 0),?_⟩
  rw [n];grind

theorem variation (p₁:affineRows X σ Z 1 0 p) (q₁:affineRows X σ Z 0 1 q)
    (l₁:affineRows X σ Z 0 0 ℓ) (head:∀i,Y i=Z i 0) (n:ℓ 0=1)
    (np:¬all_points σ X Y Z):
    ∃ρ:Fin 4→K,affineRows X σ Z 0 0 ρ ∧ ρ 0=0 ∧ (ρ 1≠0 ∨ ρ 2≠0 ∨ ρ 3≠0):=by
  apply Classical.byContradiction;intro no;apply np
  intro j
  refine ⟨p j-p 0*ℓ j,ℓ j,q j-q 0*ℓ j,?_⟩
  intro i hi
  let d:=Y i-X i*p 0-q 0
  let r:Fin 4→K:=fun k=>Z i k-X i*p k-q k-d*ℓ k
  have h:affineRows X σ Z 0 0 r:=by
    intro f l c b w
    unfold r
    rw [minus_linear l,minus_linear l,minus_linear l,l.scale,l.scale,
      p₁ f l c b w,q₁ f l c b w,l₁ f l c b w,w i hi]
    grind
  have e:r 0=0:=by unfold r d;rw [n,head];grind
  have x:¬(r 1≠0 ∨ r 2≠0 ∨ r 3≠0):=fun k=>no ⟨r,h,e,k⟩
  have y:r j=0:=by
    have c:j=0 ∨ j=1 ∨ j=2 ∨ j=3:=by omega
    grind
  unfold r d at y
  grind only

theorem planes (p₁:affineRows X σ Z 1 0 p) (q₁:affineRows X σ Z 0 1 q)
    (l₁:affineRows X σ Z 0 0 ℓ) (n:ℓ 0=1) (o:ρ 0=0)
    (h:affineRows X σ Z 0 0 ρ) (s t:K)
    (d:ρ 3-s*ρ 2+t*ρ 1≠0) (u v:K):
    ∃A B:Fin 4→K,affineRows X σ Z 1 0 A ∧ affineRows X σ Z 0 1 B ∧
      A 0=s ∧ B 0=t ∧ A 3-s*A 2+t*A 1=u ∧ B 3-s*B 2+t*B 1=v:=by
  have lift {a b:K} (f:Fin 4→K) (r:affineRows X σ Z a b f) (j w:K):
      ∃A:Fin 4→K,affineRows X σ Z a b A ∧ A 0=j ∧ A 3-s*A 2+t*A 1=w:=by
    obtain ⟨A,u,e⟩:=arbitrary_head r l₁ n j
    let c:=(w-(A 3-s*A 2+t*A 1))*(ρ 3-s*ρ 2+t*ρ 1)⁻¹
    have y:c*(ρ 3-s*ρ 2+t*ρ 1)=w-(A 3-s*A 2+t*A 1):=by
      have i:=Field.mul_inv_cancel d
      unfold c
      grind
    refine ⟨_,affine_add u h c,?_,?_⟩
    · rw [o,e];grind
    grind only
  obtain ⟨A,g,l,w⟩:=lift _ p₁ s u
  obtain ⟨B,k,m,y⟩:=lift _ q₁ t v
  exact ⟨A,B,g,k,l,m,w,y⟩
end Mast
end
end Aperture101.Motion
