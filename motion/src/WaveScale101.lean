import WaveRoute101
namespace Array101.Wave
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

def Beam (t:List (Quad V)) (z:V→K) (S:Quad V→K) (o:Role) (C:K):=
  ∀e∈t,C*rad (z (name o e)) < rad (S e)

theorem rad_delta (g:Gap dots t x) (ne:i≠o) (he:e∈t):
    1≤rad (x (name i e)-x (name o e)):=by
  obtain ⟨a,b,c⟩:=g _ he _ he
  change x e.a+1≤x e.b at a
  change x e.b+1≤x e.c at b
  change x e.c+1≤x e.d at c
  cases i <;> cases o <;> simp only [name,rad] <;> grind

def tall (R:K):=2*R+1
def arm (R:K):=2*tall R
def span (R:K):=arm R*arm R
def roof (R:K):=2*span R*span R

theorem rad_add (u v:K) : rad (u+v)≤rad u+rad v:=by
  unfold rad;grind

theorem z_link (r:Raw s t x y w R) (l:Lift t x z S T) (he:e∈t) (o i:Role):
    z (name i e)=S e*(x (name i e)-x (name o e))+z (name o e) ∧
    rad (x (name i e)-x (name o e)) ≤ 2*R:=by
  refine ⟨?_,?_⟩
  · rw [l _ he i,l _ he o];grind
  have a:=r.bx _ (designate r.gr i _ he)
  have b:=r.bx _ (designate r.gr o _ he)
  unfold Box at a b
  unfold rad;grind

theorem Beam.low (u:Beam t z S o C) (r:Raw s t x y w R) (l:Lift t x z S T)
    (c:2≤C) (he:e∈t) (ne:i≠o) :
    rad (S e)≤2*rad (z (name i e)):=by
  obtain ⟨a,_⟩:=z_link r l he o i
  have wz:=rad_delta r.gp ne he
  have m:=OrderedRing.mul_le_mul_of_nonneg_left wz (mag_nonneg (S e))
  have d:rad (S e*(x (name i e)-x (name o e))) ≤
      rad (z (name i e))+rad (z (name o e)):=by
    rw [show S e*(x (name i e)-x (name o e))=z (name i e)+ -z (name o e) by grind]
    have p:=rad_add (z (name i e)) (-z (name o e))
    rwa [show rad (-z (name o e))=rad (z (name o e)) by unfold rad;grind] at p
  rw [mag_mul] at d
  have p:=u _ he
  have w:=OrderedRing.mul_le_mul_of_nonneg_right c (mag_nonneg (z (name o e)))
  grind

theorem Beam.high (u:Beam t z S o C) (r:Raw s t x y w R) (l:Lift t x z S T)
    (c:2≤C) (he:e∈t) (i:Role) :
    rad (z (name i e))≤tall R*rad (S e):=by
  obtain ⟨a,v⟩:=z_link r l he o i
  have b:=rad_add (S e*(x (name i e)-x (name o e))) (z (name o e))
  rw [←a,mag_mul] at b
  have k:=OrderedRing.mul_le_mul_of_nonneg_left v (mag_nonneg (S e))
  have p:=u _ he
  have w:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤C by grind) (mag_nonneg (z (name o e)))
  unfold tall;grind

theorem Beam.relay (u:Beam t z S o C) (r:Raw s t x y w R) (l:Lift t x z S T)
    (c:2≤C) (he:e∈t) (hf:f∈t) (ne:i≠o) (link:name i e=name i f) :
    rad (S e)≤arm R*rad (S f):=by
  have y:=u.low r l c he ne
  rw [link] at y
  have h:=u.high r l c hf i
  unfold arm;grind

end
end Array101.Wave
