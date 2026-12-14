import ApertureLoop101
/- A genuine nonlinear direction is visible on a prescribed slot in at least one component. -/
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
variable {f₁ f₂:ChartCoef K} {b':Bool} {A:Ultra} {D₀:Diff T}

def part (a b x y:K) (yi:Bool):=if yi then x+a else y+b

def height (z:Lens K) (j:Fin 4):=z (.inl (j,true))*z (.inr none)+z (.inl (j,false))

def chosen_axis (z:Lens K) (b:Bool):=if b then z (.inr none) else height z 0

def test (m:Nat) (f:ChartCoef K) (b:Bool) (z:Lens K):=
  script m f [height z (if b then 2 else 3)+chosen_axis z b*height z 1,z (.inr none),height z 0]

theorem tint_height (j:Fin 4):Tint 2 (fun z:Lens K=>height z j):=by
  unfold height
  exact Tint.sum ((Tint.coord _).mul (Tint.coord _)) ((Tint.coord _).raise (by decide))

theorem tint_test (m:Nat) (f:ChartCoef K) (b:Bool):
    Tint (0+m*4+m*4+m*4) (test m f b):=by
  have a:Tint 2 (fun z:Lens K=>chosen_axis z b):=by
    cases b
    · exact tint_height _
    exact (Tint.coord _).raise (by decide)
  exact Tint.triplet f m (k:=4)
    (Tint.sum ((tint_height _).raise (by decide)) (a.mul (tint_height _)))
    ((Tint.coord _).raise (by decide)) ((tint_height _).raise (by decide))

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem target (x y:K) (b:Bool):
    part 0 0 x y b=x ∨ part 0 0 x y b=y:=by unfold part;cases b <;> grind

theorem axis_probe (p₁:affineRows X σ Z 1 0 p) (q₁:affineRows X σ Z 0 1 q)
    (l₁:affineRows X σ Z 0 0 ℓ) (n:ℓ 0=1)
    (h:Active m 3 f) (o:ρ 0=0) (hρ:affineRows X σ Z 0 0 ρ) (b:Bool)
    (v:ρ (if b then 2 else 3)≠0 ∨ ρ 1≠0)
    (eq:∀A B,affineRows X σ Z 1 0 A→affineRows X σ Z 0 1 B→
      ∀a d c:K,test m f b (rack3 A B a d c)=0):False:=by
  let j:Fin 4:=if b then 2 else 3
  let w:=fun x y:K=>part 0 0 x y b
  obtain ⟨l,h₀,q₀⟩:=h
  obtain ⟨l₀,f₀,r₀,g₀,rfl⟩:=in_ilist.mp h₀
  obtain ⟨l₁',f₁,r₁,g₁,rfl⟩:=in_ilist.mp g₀
  obtain ⟨l₂,f₂,r₂,g₂,rfl⟩:=in_ilist.mp g₁
  rw [List.mem_singleton.mp g₂] at q₀
  obtain ⟨y,t₀,v₀⟩:=stripe_open (co:=fun d=>f [l₀,l₁',d]) f₂ q₀ v
  obtain ⟨x,t₁,v₁⟩:=stripe_open (co:=fun i=>stripe m (fun d=>f [l₀,i,d]) y) f₁ t₀ v
  obtain ⟨z,t₂⟩:=nonzero_stripe
    (c₀:=fun i=>stripe m (fun e=>stripe m (fun d=>f [i,e,d]) y) x) f₀ t₁
  have c:script m f [z,x,y]≠0:=t₂
  obtain ⟨A,vA,eA⟩:=arbitrary_head p₁ l₁ n 0
  obtain ⟨B,vB,eB⟩:=arbitrary_head q₁ l₁ n y
  let s:=w x y
  have nz:ρ j+s*ρ 1≠0:=by
    change ρ j+s*ρ 1≠0
    change ρ j+ρ 1*x≠0 at v₁
    change ρ j+ρ 1*y≠0 at v₀
    have t:s=x ∨ s=y:=target x y b
    grind only
  let r:=z*(ρ j+s*ρ 1)⁻¹-(A j*x+B j+s*(A 1*x+B 1))*(ρ j+s*ρ 1)⁻¹
  have er:=Field.mul_inv_cancel nz
  have g:=eq _ _ vA (affine_add vB hρ r) x 0 0
  let g₁:=rack3 A (fun i=>B i+r*ρ i) x 0 0
  have y₀:height g₁ 0=y:=by
    change A 0*x+(B 0+r*ρ 0)=y
    rw [eA,eB,o];grind
  have y₁:chosen_axis g₁ b=s:=by
    unfold chosen_axis
    rw [y₀]
    change (if b then x else y)=part 0 0 x y b
    unfold part;grind
  have y₂:height g₁ j+s*height g₁ 1=z:=by
    change A j*x+(B j+r*ρ j)+s*(A 1*x+(B 1+r*ρ 1))=_
    unfold r
    grind only
  apply c
  change script m f [height g₁ j+chosen_axis g₁ b*height g₁ 1,x,height g₁ 0]=0 at g
  rw [y₀,y₁,y₂] at g
  exact g
end Mast

end
end Aperture101.Motion
