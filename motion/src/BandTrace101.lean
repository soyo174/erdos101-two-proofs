import BandOrbit101
namespace Array101.Band
open Lean.Grind Classical Array101.Hol Array101.Affinity Array101.OrderCut
open CapAD101 (Quad)
open Aperture101 Aperture101.Meridian
open Array101.Hol.Physical (Barrier sides)
open CapVal101 CapViewAD101
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t : List (Quad V)} {a b c j : Quad V → V} {u v x y : V → K}
  {F : V → Map K} {w : Quad V → K×K} {R : K} {n d k A : Nat}

open Aperture101.Net (dots)
variable {i o r q b' p : Role} {I : Nat}

theorem view_record (g : Grid s t x y w R i o d I) (rot : Turn V i o r q b' p k)
    (tp : 0<t.length) :
    ∃F : V → Map K,
      Sides s t (name r) (name q) (name b') y y ∧
      Rides t (name r) (name q) (name b') y y F ∧
      Guard t (name r) (name q) (name b') (name p) y y F ∧
      ∀e∈t,∀f∈t,y (name r e)=y (name r f) → y (name q e)=y (name q f) → w e=w f := by
  have d0 := rot.different
  simp at d0
  have rq : r≠q := by grind
  have rb : r≠b' := by grind
  have qb : q≠b' := by grind
  have rp : r≠p := by grind
  have qp : q≠p := by grind
  have bp : b'≠p := by grind
  have fix : FixedPair r q t x := by
    rcases rot.way with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.pair
    exact fun _ e _ f => (g.pair _ e _ f).symm
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos tp
  let X := x (name r e)
  let Y := x (name q e)
  let F := lines X Y x y
  have ax : anchoredAt t x (name r) X := fun _ h => (fix _ h _ he).1
  have by' : anchoredAt t x (name q) Y := fun _ h => (fix _ h _ he).2
  have ex (u : Role) (z : r≠u) (f : Quad V) (hf : f∈t) : X≠x (name u f) := by
    rw [←ax _ hf];exact disjoint_at g.gap z f hf
  have ey (u : Role) (z : q≠u) (f : Quad V) (hf : f∈t) : Y≠x (name u f) := by
    rw [←by' _ hf];exact disjoint_at g.gap z f hf
  have cf : Rides t (name r) (name q) (name b') y y F :=
    route ax by' (Gridtrack g r) (Gridtrack g q) (Gridtrack g b')
      (disjoint_at g.gap rb) (disjoint_at g.gap qb)
  have jf : Rides t (name r) (name q) (name p) y y F :=
    route ax by' (Gridtrack g r) (Gridtrack g q) (Gridtrack g p)
      (disjoint_at g.gap rp) (disjoint_at g.gap qp)
  have xy : X≠Y := disjoint_at g.gap rq e he
  obtain ⟨a,b,Z,real⟩ := g.physical
  refine ⟨F,⟨real.gr.nd,Gridknown g r,Gridknown g q,Gridknown g b',
    fun _ a _ b => role_unique real.gr rq a b,
    fun _ a _ b => role_unique real.gr rb a b,
    fun _ a _ b => role_unique real.gr qb a b,?_⟩,cf,crossing cf jf ?_,?_⟩
  · intro z hz u hu eq
    rw [←cf z hz,←cf u hu,eq]
    exact ⟨fun h => by rw [h],Map.injective⟩
  · intro f hf
    exact apart xy (ex b' rb f hf) (ey b' qb f hf) (ex p rp f hf) (ey p qp f hf)
      (disjoint_at g.gap bp f hf)
  intro i hi j hj
  exact reveal (fun _ a _ b => (fix _ a _ b).1) (fun _ a _ b => (fix _ a _ b).2)
    (disjoint_at g.gap rq) (Gridtrack g r) (Gridtrack g q) hi hj
end
end Array101.Band
#print axioms Array101.Band.view_record