import ApertureFaithful101
/- Uniform algebraic genericity on every sufficiently large physical chart. -/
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


theorem spring (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D Q k m:Nat):
    ∃N:Nat,0<N ∧ ∃δ:K,0<δ ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w R → N≤s.length → s.length^2≤D*t.length →
      ∀n≤m,evasion x w t (spinRole k .D) n (n+n) Q δ:=by
  obtain ⟨B,r⟩:=Sundial.arch cp R
  have m₀:R<((B+1:Nat):K):=by rw [Semiring.natCast_succ];grind
  let L:=Q+m+m+1
  obtain ⟨N,p,δ,a,g⟩:=authentic law cg bar cp (spinRole k .D) (B+1) (D+1)
    L L L (by omega) (by omega) (by unfold L;omega)
  refine ⟨N,p,δ,a,?_⟩
  intro s t x y w h n j i b
  have f:Raw s t x y w ((B+1:Nat):K):=
    ⟨h.gr,h.th,h.sh,h.gp,fun _ a=>(h.bx _ a).widen (Std.le_of_lt m₀)⟩
  exact (g f n (Nat.le_trans j (Nat.mul_le_mul_right _ (Nat.le_succ D)))).smaller
    (by unfold L;omega) (by unfold L;omega) (by unfold L;omega)

theorem rare_row (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D Q k m:Nat):
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w R → N≤s.length → s.length^2≤D*t.length →
      ∀n≤m,clearRow n 5 Q t (row5 k x w):=by
  obtain ⟨N,p,δ,z,g⟩:=spring law cg bar cp R D Q k m
  exact ⟨N,p,fun h a d _ j=>finite_clear (g h a d _ j) z⟩

/-- Raw form: the denominator is the whole declared vertex budget; no lower density needed. -/
theorem sparse_row (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k m:Nat):
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w R → N≤s.length →
      ∀n≤m,∀f:ChartCoef K,(∃i∈ilist n 5,f i≠0) →
        D*count t (fun e=>script n f (row5 k x w e)=0)<s.length^2:=by
  obtain ⟨N,p,g⟩:=rare_row law cg bar cp R D D k m
  refine ⟨N,p,?_⟩
  intro s t x y w h a n b f u
  by_cases j:s.length^2≤D*t.length
  · exact Nat.lt_of_lt_of_le (g h a j n b f u) (sides h.gr).2.2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) (Nat.lt_of_not_ge j)

end
end Aperture101.Motion
