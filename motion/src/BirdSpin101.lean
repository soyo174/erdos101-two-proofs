import BirdTrail101
namespace Array101.Bird
open Array101.Wave
open Array101.Abel (charge box mem_box box_length selected)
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
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t l : List (Quad V)} {a b c j : Quad V → V} {x y : V → K}
  {w : Quad V → K×K} {R δ : K} {n d k I J B : Nat}
  {A:Ultra} {X Y:Nat→V→K} {W:Nat→Quad V→K×K} {H:Signal K}
  {e f:Quad V} {i o:Role}
variable {m M N:Nat}
variable {β μ α z :V→K} {p q r u v : V}
open Aperture101.Motion (avoid_one)
variable {S T : Quad V → K} {u₀ v₀ w₀ C ρ ε h : K}
open Net (rad rad_box)
open Burst (mag_mul mag_nonneg)
variable {L T₁ :List (K×K)} {G:List K} {a₀ b₀ c₀ d₀ : K} {P:V→Prop}

open Array101.Glass
open Aperture101.Motion (Jet Foot Flex)
open Aperture101.Trace Aperture101.Drift
variable {J:V→Jet K} {W:Quad V→K×K} {U U₀ V₀:K→Prop} {q₀:Role}

theorem change_frame {r f m a u j m' b':K} {p:Jet K}
    (fr:f*(8+h*r)=r) (m₀:m'*(8+h*r)=(1-h*f)*m)
    (a₀:b'*(8+h*r)=(1-h*f)*a-2*h*m'*m)
    (j₀:j=(8+h*r)*u)
    (v:p.dy=r*p.dx+m*u) (w:p.ay=r*p.ax+2*m*p.dx+a*u):
    p.dy=f*(8*p.dx+h*p.dy)+m'*j ∧
      p.ay=f*(8*p.ax+h*p.ay)+2*m'*(8*p.dx+h*p.dy)+b'*j:=by
  have k:8*p.dx+h*p.dy=(8+h*r)*p.dx+h*m*u:=by grind
  rw [j₀]
  constructor
  · rw [←Semiring.mul_assoc,m₀];grind
  rw [←Semiring.mul_assoc b',a₀,k]
  have e:=congrArg (fun c:K=>c*p.dx) m₀
  grind

theorem spin (a:Raw s t x y w R) (q:Raw s t (tilt h x y) y W (8*R+3))
    (u:e∈t) (r:Travel t x w J)
    (safety:∀i∈s,(shear h J i).dx=0→still J i)
    (j:only k (still J) e):Flex k e (tilt h x y) (W e).1 (shear h J):=by
  obtain ⟨m,b,m₁,b₁,l⟩:=r.moves _ u
  obtain ⟨v,f⟩:=chart_offset a q u
  let t:=8+h*(w e).1
  let d:=1-h*(W e).1
  let m':=d*m*t⁻¹
  let a':=(d*m₁-2*h*m'*m)*t⁻¹
  have f₁:m'*t=d*m:=by unfold m';rw [Semiring.mul_assoc,Field.inv_mul_cancel v,Semiring.mul_one]
  have f₂:a'*t=d*m₁-2*h*m'*m:=by unfold a';rw [Semiring.mul_assoc,Field.inv_mul_cancel v,Semiring.mul_one]
  let p:=pick k .D e
  have n:=j.1
  have q₀:=r.fixed _ u (spinRole k .D) n
  obtain ⟨e₁,e₂⟩:=l (spinRole k .D)
  change (J p).dy=_+m*x p+b at e₁
  change (J p).ay=_+2*m*(J p).dx+m₁*x p+b₁ at e₂
  have dx:(J p).dx=0:=n.1
  have dy:(J p).dy=0:=n.2
  have ax:(J p).ax=0:=q₀.1
  have ay:(J p).ay=0:=q₀.2
  have g₁:m*x p+b=0:=by rw [dx,dy] at e₁;grind
  have g₂:m₁*x p+b₁=0:=by rw [ax,ay,dx] at e₂;grind
  refine ⟨m',a',?_⟩
  intro i ni
  let z:=pick k i e
  obtain ⟨z₁,z₂⟩:=l (spinRole k i)
  change (J z).dy=(w e).1*(J z).dx+m*x z+b at z₁
  change (J z).ay=(w e).1*(J z).ax+2*m*(J z).dx+m₁*x z+b₁ at z₂
  have h₁:=a.sh e u z (chosen _ e)
  have h₂:=a.sh e u p (chosen _ e)
  refine ⟨fun c=>j.2 _ ni (safety z (designate a.gr _ e u) c),?_⟩
  exact change_frame (p:=J z) (u:=x z-x p) (j:=tilt h x y z-tilt h x y p)
    f f₁ f₂ (by unfold tilt;grind) (by grind) (by grind)

theorem rare (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k:Nat):
    ∃N:Nat,∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K} {J:V→Jet K},
      N≤s.length→Raw s t x y w R→Travel t x w J→
        D*count t (only k (still J))<s.length^2:=by
  obtain ⟨N,p⟩:=Motion.few_jets law cg bar cp (8*R+3) D k
  refine ⟨N,?_⟩
  intro s t x y w J n a r
  obtain ⟨h,small,g⟩:=rotating s x y J
  obtain ⟨W,q⟩:=Glass.chart a _ small
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left D (count_mono t
    (fun e u h=>spin a q u r g h))) (p n q _)


end
end Array101.Bird

#print axioms Array101.Bird.rare