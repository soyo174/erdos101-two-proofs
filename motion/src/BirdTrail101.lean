import GlassSingle101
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

def still (J:V→Jet K) (p:V):=(J p).dx=0 ∧ (J p).dy=0

structure Travel (t:List (Quad V)) (x:V→K) (w:Quad V→K×K) (J:V→Jet K):Prop where
  moves:∀e∈t,∃m b a c:K,∀i:Role,let p:=name i e
    ;(J p).dy=(w e).1*(J p).dx+m*x p+b ∧
      (J p).ay=(w e).1*(J p).ax+2*m*(J p).dx+a*x p+c
  fixed:∀e∈t,∀i:Role,let p:=name i e;still J p→(J p).ax=0 ∧ (J p).ay=0

def shear (h:K) (J:V→Jet K):V→Jet K:=fun i=>
  ⟨8*(J i).dx+h*(J i).dy,(J i).dy,8*(J i).ax+h*(J i).ay,(J i).ay⟩

theorem rotating (s : List V) (x y:V→K) (J:V→Jet K):
    ∃h:K,(∀i∈s,Box 3 (h*y i)) ∧ ∀i∈s,(shear h J i).dx=0→still J i:=by
  obtain ⟨b,g⟩:=Foil.preserve s (fun i=>(J i).dy) (fun i=>8*(J i).dx)
  let l:=s.map (sky x y)
  let r:=(if 0<b then b else 0)+Glass.roof l
  have q:=cover_plus l
  have a:b<r ∧ 0<r ∧ Glass.roof l≤r:=by unfold r;grind
  have u:=pos_inv a.2.1
  refine ⟨r⁻¹,?_,?_⟩
  · intro i hi
    have m:rad (y i)≤r:=Std.le_trans
      (cover (L:=l) (x:=x) (List.mem_map_of_mem hi)) a.2.2
    have h:=OrderedRing.mul_le_mul_of_nonneg_left m (show 0≤r⁻¹ by grind)
    rw [Field.inv_mul_cancel (show r≠0 by grind)] at h
    rw [←rad_box,mag_mul,show rad r⁻¹=r⁻¹ by unfold rad;grind]
    grind
  intro i hi v
  simp only [shear] at v
  have z:=congrArg (fun q=>r*q) v
  obtain ⟨w,b⟩:=g r a.1 i hi (by grind)
  unfold still;grind

theorem chart_offset (a:Raw s t x y w R) (q:Raw s t (tilt h x y) y W (8*R+3))
    (u:e∈t):8+h*(w e).1≠0 ∧ (W e).1*(8+h*(w e).1)=(w e).1:=by
  let v:=8+h*(w e).1
  have e₀:=a.sh e u e.a (.inl rfl)
  have e₁:=a.sh e u e.b (.inr (.inl rfl))
  have g:=q.sh e u e.a (.inl rfl)
  have g':=q.sh e u e.b (.inr (.inl rfl))
  have d:tilt h x y e.a+1≤tilt h x y e.b:=(q.gp e u e u).1
  have z:tilt h x y e.b-tilt h x y e.a=v*(x e.b-x e.a):=by unfold tilt v;grind
  have vn:v≠0:=by intro eq;rw [eq] at z;grind
  have j:(x e.b-x e.a)≠0:=by intro eq;rw [eq] at z;grind
  have m:((W e).1*v-(w e).1)*(x e.b-x e.a)=0:=by grind
  exact ⟨vn,by change (W e).1*v=_;grind⟩


end
end Array101.Bird

#print axioms Array101.Bird.chart_offset