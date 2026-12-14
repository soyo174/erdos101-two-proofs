import ApertureFlora101
/- Uniform finite escape for polynomial loci in physical coordinates. -/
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


def trace5 (k:Nat) (g:V→K) (w:Quad V→K×K) (P:Chart K) (e:Quad V) :=
  P (g (pick k .C e)) (g (pick k .B e)) (g (pick k .A e)) (w e).1 (w e).2

theorem sparse_plot (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D k m:Nat):
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w R → N≤s.length →
      ∀P:Chart K,Plot m P→(∃x y z s t,P x y z s t≠0) →
        D*count t (fun e=>trace5 k x w P e=0)<s.length^2:=by
  obtain ⟨N,p,j⟩:=sparse_row law cg bar cp R D k m
  refine ⟨N,p,?_⟩
  intro s t x y w g u P h hit
  obtain ⟨a,b,c,r,l,v⟩:=hit
  obtain ⟨f,ef⟩:=h.expand
  have use:∃i∈ilist m 5,f i≠0:=by
    apply Classical.byContradiction
    intro no
    exact v ((ef a b c r l).symm.trans (script_zero (fun i a=>Classical.byContradiction
      fun t=>no ⟨_,a,t⟩)))
  simpa only [row5,trace5,ef] using j g u m (Nat.le_refl _) f use

theorem sparse_curve (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K)
    (cp:Supremum K) (R:K) (D m:Nat) (i:Role):
    ∃N:Nat,0<N ∧
    ∀{s:List V} {t:List (Quad V)} {x y:V→K} {w:Quad V→K×K},
      Raw s t x y w R → N≤s.length →
      ∀P:K→K→K,ScreenPoly K m P→liveCurve P →
        D*count t (fun e=>P (x (name i e)) (y (name i e))=0)<s.length^2:=by
  have spin:∃k,spinRole k .C=i:=by
    cases i
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  obtain ⟨k,rfl⟩:=spin
  obtain ⟨N,p,j⟩:=sparse_plot law cg bar cp R D k (3+m*4)
  refine ⟨N,p,?_⟩
  intro s t x y w g u P h hit
  obtain ⟨a,b,v⟩:=hit
  have live : ∃x y z s t:K,P x (s*x+t)≠0:=⟨a,0,0,0,b,by rw [show (0:K)*a+b=b by grind];exact v⟩
  apply Nat.lt_of_le_of_lt _ (j g u _ (seeds shootA h) live)
  apply Nat.mul_le_mul_left
  apply count_mono
  intro e he v
  have l:=g.sh _ he _ (Meridian.chosen (spinRole k .C) e)
  rw [l] at v
  exact v

end
end Aperture101.Motion
