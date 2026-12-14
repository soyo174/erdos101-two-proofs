import FoilShade101
import SailTide101
import ApertureCompass101
namespace Array101.Foil
open Array101.Sail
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

def ridge (x:V→K) (k:Nat) (e:Quad V):=
  ((x (pick k .B e)-x (pick k .D e))*(x (pick k .C e)-x (pick k .A e)))/
  ((x (pick k .A e)-x (pick k .D e))*(x (pick k .C e)-x (pick k .B e)))

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ridge_formula {a b c d:K} (ba:b≠d) (bc:c≠d) (ab:a≠d) (u:b≠c):
    ((a-d)⁻¹-(c-d)⁻¹)*((b-d)⁻¹-(c-d)⁻¹)⁻¹=((b-d)*(c-a))/((a-d)*(c-b)):=by
  have r:=Field.inv_mul_cancel (by grind : a-d≠0)
  have t:=Field.inv_mul_cancel (by grind : b-d≠0)
  have q:=Field.inv_mul_cancel (by grind : c-d≠0)
  have z:=Field.inv_mul_cancel (by have:=invert ba bc u;grind : (b-d)⁻¹-(c-d)⁻¹≠0)
  have l:=Field.div_mul_cancel (by grind : (a-d)*(c-b)≠0) (x:=(b-d)*(c-a))
  grind

theorem glare (p:Spray A R H J I t x y w X Y W) (k Q:Nat)
    (fix:∀e∈t,x (pick k .D e)=δ)
    (live:0<t.length) (high:need (toll (Q*J))<I) :
    Q*Hol.count t (fun e=>¬time_read t (fun i=>y (pick k .D i)) (ridge x k e))<t.length:=by
  obtain ⟨n,s,r,den⟩:=Ultra.exists_at (tide p).real
  have cap:t.length≤s.length^2:=(sides r.gr).2.2
  have np:0<s.length:=by
    by_cases z:s.length=0
    · rw [z] at cap
      have w:0^2=0:=rfl
      omega
    omega
  have cold (q):need (toll (Q*J))*(block t w q).length<s.length^2:=by
    by_cases h:(block t w q).length=0
    · rw [h,Nat.mul_zero];exact Nat.pow_pos np
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right high (by omega)) (Nat.le_trans (p.thin q) cap)
  have aj:split t (pick k .A) (pick k .D) x:=
    disjoint_at p.sample.gap (spin_ne k (by simp :Role.A≠.D))
  have bj:split t (pick k .B) (pick k .D) x:=
    disjoint_at p.sample.gap (spin_ne k (by simp :Role.B≠.D))
  have q:=chart p k
  have i:=Nat.lt_of_lt_of_le (estimate (seats r.gr k) q fix aj bj np cold) den
  have w (e) (he:e∈t):shape (pick k .A) (pick k .B) (pick k .C) (angle x δ) e = ridge x k e:=by
    rw [←fix e he]
    exact ridge_formula (bj _ he) (q.cj _ he) (aj _ he) (q.bc _ he)
  rw [Nat.mul_comm Q J,Nat.mul_assoc] at i
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left Q ?_) (Nat.lt_of_mul_lt_mul_left i)
  apply (r.gr.nd.sublist (show (Hol.select t (fun e=>¬time_read t
    (fun i=>y (pick k .D i)) (ridge x k e))).Sublist t from List.filter_sublist)).length_le_of_subset
  intro e he
  obtain ⟨j,m⟩:=select_in he
  exact Abel.selected.mpr ⟨j,by rwa [w e j]⟩

end
end Array101.Foil
#print axioms Array101.Foil.glare