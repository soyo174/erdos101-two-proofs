import MossAnchor101
namespace Array101.Tilt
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

def East (t:List (Quad V)) (x β:V→K) (k:Nat):=
  ∀e∈t,∃z:K,z≠0 ∧ ∀i:Role,i≠.D→β (pick k i e)=z*(x (pick k i e)-x (pick k .D e))

def scale (β:V→K) (i:V):= (β i)⁻¹

structure Lift (x y μ : V→K) (p q u:V) : Prop where
  nz : μ p≠0
  nz' : μ q≠0
  side : μ q-μ p≠0
  dx : μ q*x q-μ p*x p=(μ q-μ p)*x u
  dy : μ q*y q-μ p*y p=(μ q-μ p)*y u

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem real_pair (g:FrameGraph s t (point x y)) (hp:p∈s) (hq:q∈s)
    (a:x p=x q) (b:y p=y q):p=q:=by
  apply Classical.byContradiction
  intro n
  obtain ⟨i,j,no⟩:=g.g.points.distinct p hp q hq n
  have v:point x y p=point x y q:=by funext w;simp only [point,a,b]
  exact no (by rw [v,wedge];grind)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_mul {a r z:K} (b:β p=z*(a-r)) (n:a≠r) (f:z≠0):
    scale β p≠0 ∧ scale β p*(a-r)=z⁻¹:=by
  have h:=Field.mul_inv_cancel (show z*(a-r)≠0 by grind)
  have k:=Field.mul_inv_cancel f
  unfold scale
  rw [b]
  constructor
  · grind
  · have w:z*((z*(a-r))⁻¹*(a-r)-z⁻¹)=0:=by grind
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem height (sh:Net.Shines t x y w) (m:e∈t) (i:Role):
    y (name i e)=(w e).1*x (name i e)+(w e).2:=by
  exact sh e m _ (by cases i <;>first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))

theorem lifted (g:Raw s t x y w R) (m:East t x β k) (em:e∈t)
    (lo:i≠.D) (ro:o≠.D) (ne:i≠o):
    Lift x y (scale β) (pick k i e) (pick k o e) (pick k .D e):=by
  obtain ⟨z,hh,v⟩:=m e em
  have j (i:Role) : y (pick k i e)=(w e).1*x (pick k i e)+(w e).2:=height g.sh em _
  obtain ⟨h,p⟩:=scale_mul (v _ lo) (disjoint_at g.gp (spin_ne k lo) e em) hh
  obtain ⟨f,q⟩:=scale_mul (v _ ro) (disjoint_at g.gp (spin_ne k ro) e em) hh
  have t:x (pick k i e)≠x (pick k o e):=disjoint_at g.gp (spin_ne k ne) e em
  change scale β (pick k i e)*(x (pick k i e)-x (pick k .D e))=_ at p
  change scale β (pick k o e)*(x (pick k o e)-x (pick k .D e))=_ at q
  refine ⟨h,f,?_,?_,?_⟩
  · intro bad
    have eq:scale β (pick k o e)=scale β (pick k i e):=by grind
    rw [eq] at q
    have u:scale β (pick k i e)*(x (pick k i e)-x (pick k o e))=0:=by grind
    grind
  · grind
  · rw [j,j,j];grind

end
end Array101.Tilt
#print axioms Array101.Tilt.lifted
