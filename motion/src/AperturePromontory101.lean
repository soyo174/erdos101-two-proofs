import ApertureSight101
import ApertureCitadel101
/- The finite-to-generic bridge for one fixed role; no smoothness, order or completeness on the resulting field. -/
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

structure Generic (K:Type) [Field K] where
  T:K→Prop
  x:Role→K
  y:Role→K
  P:Role→Jet K
  s:K
  t:K
  char:Unramified K
  base:Base T
  gen:Free T [t,s,x .A,x .B,x .C]
  pos:∀i,y i=s*x i+t
  nz:∀i,i≠.D→(P i).dx≠0
  affine:∃m,∀i,i≠.D→(P i).dy=s*(P i).dx+m*(x i-x .D)
  across:∀i j,i≠.D→j≠.D→i≠j→Transfer T (x i) (y i) (P i) (x j) (y j) (P j)
  still:NoField T x y P
  direct:NoCentre T x y P

theorem from_draw (A:Ultra) (g:∀n,Drawn cp k D n R (M n) (E n)):Nonempty (Generic (Cloud A K)):=by
  have h (n:Nat):=choose_spec ((g n).flex _ (g n).em)
  let v n:=choose ((g n).flex _ (g n).em)
  let J n i:=(M n).j (pick k i (E n))
  let X n i:=(M n).x (pick k i (E n))
  have nh(n i)(u:i≠Role.D) : (J n i).dx≠0:=(choose_spec (h n) i u).1
  have aff(n i)(u:i≠Role.D) :
      (J n i).dy=((M n).w (E n)).1*(J n i).dx+v n*(X n i-X n .D):=(choose_spec (h n) i u).2.1
  refine ⟨storage A cp M k,freeze A M E k,north A M E k,collate A M E k,gradient A M E,intercept A M E,
    ?_,records_base _ _ _,open_air A g,?_,?_,⟨mk A v,?_⟩,transfer A g,away_field A g,away_centre A g⟩
  · intro j m
    exact (diff_iff A (fun _=>(j:K)) (fun _=>0)).mpr (A.all (fun _=>characteristic K _ m))
  · intro i
    apply (agree_iff A (fun n=>(M n).y (pick k i (E n)))
      (fun n=>((M n).w (E n)).1*(X n i)+((M n).w (E n)).2)).mpr
    apply A.all
    intro n
    apply (g n).raw.sh _ (g n).em
    unfold pick
    cases spinRole k i <;> simp [name,CapRoles101.Quad.Uses,CapBall101.convert]
  · intro i u
    exact (diff_iff A (fun n=>(J n i).dx) (fun _=>0)).mpr (A.all fun n=>nh n i u)
  intro i u
  exact (agree_iff A (fun n=>(J n i).dy) (fun n=>((M n).w (E n)).1*(J n i).dx+
    v n*(X n i-X n .D))).mpr (A.all (fun n=>aff n i u))

theorem from_refined (law:NoCode V K) (bar:Barrier V K) (cp:Supremum K)
    (g:Refined V R k J) : Nonempty (Generic (Cloud Germ.free K)):=by
  let h:=draw law bar cp g
  exact from_draw (M:=fun n=>choose (h n))
    (E:=fun n=>choose (choose_spec (h n))) Germ.free (fun n=>choose_spec (choose_spec (h n)))

theorem from_flow (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H) (p:inclined V k H δ): Nonempty (Generic (Cloud Germ.free K)):=by
  obtain ⟨J,_,h⟩:=fleet law cg bar cp b g p
  exact from_refined law bar cp h

end
end Aperture101.Motion
