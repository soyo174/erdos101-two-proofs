import ApertureBrush101
import LatticeClass101
/- No meromorphic velocity having the generic five parameters and avoiding all fields at the same time. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian
open Array101.Pearl (trace live xfield yfield)

theorem Generic.empty (h:Generic K):False:=by
  obtain ⟨r,L,M,P⟩:=h.model
  have w:=P.grid .C (by intro e;cases e)
  obtain ⟨u,v,a,b,c,d,f,g,su,sv,sa,sb,sc,sd,sf,sg,eq⟩:=
    Array101.Lattice.classify h.char h.base w.px w.py w.den ⟨_,_,w.nz⟩ P.line
  have A:=P.grid .A (by intro e;cases e)
  have B:=P.grid .B (by intro e;cases e)
  have ma:=eq _ _ A.nz
  have mb:=eq _ _ B.nz
  obtain ⟨x₁,x₂,y₁,y₂⟩:=P.agrees
  rw [x₁,y₁,A.values.1,A.values.2] at ma
  rw [x₂,y₂,B.values.1,B.values.2] at mb
  apply h.still _ _ _ _ _ _ _ _ su sv sa sb sc sd sf sg _ ma mb
  unfold Array101.Pearl.live
  have nz:=h.nz .A (by intro e;cases e)
  have e:=ma.1
  unfold xfield at e
  grind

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


theorem not_inclined (law:NoCode V K) (cg:Cages V K) (bar:Barrier V K) (cp:Supremum K)
    (b:0<B) (g:Flow V (B:K) D H):¬inclined V k H δ:=by
  intro z
  obtain ⟨h⟩:=from_flow law cg bar cp b g z
  exact h.empty

end
end Aperture101.Motion
