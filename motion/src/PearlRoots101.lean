import TiltBridge101
import SpurTrio101
namespace Array101.Pearl
open Aperture101.Motion
open Array101.Sail Array101.Affinity
open Lean.Grind Classical Array101.Hol Array101.OrderCut Array101.Band
open CapAD101 (Quad)
open Aperture101 Aperture101.Germ Aperture101.Meridian Aperture101.Glint
open Array101.Hol.Physical (Barrier Cages sides)
open CapVal101 CapViewAD101
open Aperture101.Net (dots)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] 
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I Q D B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
variable {J:V→Jet K}
variable {u₀ v₀ a₀ b₀ c₀ d₀ f₀ g₀ x₀ y₀ r₀ :K}

def live (u v a b c d f g:K):Prop:=
  u≠0 ∨ v≠0 ∨ a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0 ∨ f≠0 ∨ g≠0

def xfield (u a b f g x y:K):K := u+a*x+b*y+(f*x+g*y)*x

def yfield (v c d f g x y:K):K := v+c*x+d*y+(f*x+g*y)*y

def characteristic (u v a b c d f g:K) : List K :=
  [f*v*b+g*c*u-f*u*d-g*v*a,b*c-a*d-f*u-g*v,0-a-d]

theorem spectrum {u v a b c d f g x y:K}
    (p:xfield u a b f g x y=0) (q:yfield v c d f g x y=0):
    monic (characteristic u v a b c d f g) (f*x+g*y)=0:=by
  suffices ∀r:K,r=f*x+g*y→monic (characteristic u v a b c d f g) r=0 from this _ rfl
  intro r e
  unfold xfield at p
  unfold yfield at q
  rw [←e] at p q
  have k: r*((a+r)*(d+r)-b*c) = f*(v*b-u*(d+r))+g*(c*u-v*(a+r)):=by
    calc
      _ = (f*x+g*y)*((a+r)*(d+r)-b*c) :=congrArg (fun z=>z*((a+r)*(d+r)-b*c)) e
      _ = _ :=by grind
  simp only [characteristic,monic]
  grind

theorem slice {u v a b c d f g:K} (n:live u v a b c d f g) (r:K):
    ∃A B C:K,(A≠0∨B≠0∨C≠0) ∧ ∀x y:K,
      xfield u a b f g x y=0→yfield v c d f g x y=0→f*x+g*y=r→A*x+B*y+C=0:=by
  by_cases h:f≠0∨g≠0∨0-r≠0
  · exact ⟨f,g,0-r,h,by intros;grind⟩
  by_cases e:a+r≠0∨b≠0∨u≠0
  · refine ⟨a+r,b,u,e,?_⟩
    intro x y m _ v;unfold xfield at m;rw [v] at m;grind
  refine ⟨c,d+r,v,by unfold live at n;grind,?_⟩
  intro x y _ m v;unfold yfield at m;rw [v] at m;grind

theorem lined {A B C x y x' y' z w:K}
    (n:A≠0∨B≠0∨C≠0) (p:A*x+B*y+C=0) (q:A*x'+B*y'+C=0) (r:A*z+B*w+C=0):
    z*(y-y')-w*(x-x')+(x*y'-x'*y)=0:=by
  have s:A*(z*(y-y')-w*(x-x')+(x*y'-x'*y))=0:=by grind
  have t:B*(z*(y-y')-w*(x-x')+(x*y'-x'*y))=0:=by grind
  grind

end
end Array101.Pearl
#print axioms Array101.Pearl.spectrum
#print axioms Array101.Pearl.slice
#print axioms Array101.Pearl.lined
