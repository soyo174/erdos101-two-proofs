import BirdGale101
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

open Array101.Chime
open Aperture101.Motion (Diff Flux Keeps)
variable {s₁ s₂:List V} {r r' r₁ r₂:List K} {q₁ D H₀ g₀ b h₀:Nat} {T₁' : List (Quad V)}

open Aperture101.Variation (pencil mesh_of)

theorem capacity (cp:Supremum K) (r:Raw s t x y w R)
    (p:Propagates s t x y w (B+2*d)) (d₀:0<d) (big:4*d≤s.length)
    (u:s.length^2≤d*t.length) (U:K→Prop):
    cost U (values s t x y w)≤8192*d:=by
  obtain ⟨v,F,i,j,g,_,sh,gp,l,a,q,h⟩:=Variation.cut d₀ big u r.gr r.th r.sh r.gp
  have n:s.length≤2*d*v.length:=by
    have m:=Nat.le_trans q (Nat.mul_le_mul_left _ (sides g).2.2)
    have b:=Nat.le_mul_of_pos_left (v.length^2) (show 0<2*d by omega)
    have c:=Nat.le_trans m (Nat.mul_le_mul_left (2*d) b)
    have z:s.length^2≤(2*d*v.length)^2:=by grind
    rw [Nat.pow_two,Nat.pow_two] at z
    apply Nat.le_of_not_lt
    intro b
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_lt_of_lt b b) z
  have e:=passage p U i.subset g.nv j.subset (Nat.le_trans n
    (Nat.mul_le_mul_right _ (show 2*d≤B+2*d by omega)))
  obtain ⟨E,t,b,k⟩:=(mesh_of g sh gp h).pins l cp (Nat.le_trans i.length_le a)
  have a:Photo v F x y w (4096*d):=by
    refine ⟨g,sh,?_,E,t,b,k⟩
    intro f hf
    have h:x f.a+1≤x f.b:=(gp _ hf _ hf).1
    grind
  obtain ⟨l,m,p⟩:=Germ.rank a U
  rw [←cost_eq e]
  exact Nat.le_trans (cost_le p) (by omega)

def Room (V:Type) (R:K) (d H B N:Nat):=
  ∀ {s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
  N≤s.length→Raw s t x y w R→Strong s t H→s.length^2≤d*t.length→
  Propagates s t x y w B ∧ ∀U:K→Prop,cost U (values s t x y w)≤8192*d

theorem room (law:Abel.NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (d H B:Nat) (dp:0<d):
    ∃m:Nat,∀N≥m,Room V R d H B N:=by
  obtain ⟨m,a⟩:=freeze law cg bar cp R H (B+2*d) (by omega)
  refine ⟨4*d+m,?_⟩
  intro N ng s t x y w n g p v
  have b:=a (show m≤s.length by omega) g p
  refine ⟨fun U f h=>b U f (Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))),
    capacity cp g b dp (by omega) v⟩


end
end Array101.Bird

#print axioms Array101.Bird.room