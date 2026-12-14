import PalmScope101

/-! Two geometric chart tests with uniform error tolerance. The curved
test needs only the combinatorial inequalities on the exact limiting chart;
the flat test allows arbitrary abelian coordinate groups. -/
namespace Array101.Abel.Palette
open Lean.Grind Classical Array101.Hol Aperture101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1500000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {P : Task K}
  {s : List V} {t : List (Quad V)} {x y θ : V → K} {Z : Quad V → K × K}
  {e f : Quad V} {ε η R : K}


structure FlatCode (P : Task K) {G : Type} [IntModule G] (A B C : K → G) : Prop where
  row : ∀ u v z d, Focus P u v z d → A u + B v = C z
  side : ∀ u v z d u' v' z', Focus P u v z d → Focus P u' v' z' d → C z = C z' → A u = A u'
  recover : ∀ u v z d u' v' z' d', Focus P u v z d → Focus P u' v' z' d' →
    A u = A u' → B v = B v' → C z = C z' → u=u' ∧ v=v' ∧ z=z'

theorem FlatCode.avoid {G : Type} [IntModule G] {A B C : K → G} (h : FlatCode P A B C)
    (law : NoCode V K) (bar : Barrier V K) (cage : Cages V K) (cp : Supremum K) : Avoid V P := by
  refine Pressure.avoid ?_ cage cp
  intro D R dp rp
  obtain ⟨J,p,ε,hε,ban⟩ := Chase.flat law bar cage cp D R dp rp
  refine ⟨J,p,ε,hε,?_⟩
  intro s t x y Z sz dense gr thin sh gap bd θ hold
  obtain ⟨e,he,f,hf,ha,hb,hc,no⟩ := ban (a:=fun i => A (θ i)) (b:=fun i => B (θ i))
    (c:=fun i => C (θ i)) sz dense gr thin sh gap bd
    (fun e he => h.row _ _ _ _ (hold _ he))
    (fun e he f hf eq => h.side _ _ _ _ _ _ _ (hold _ he)
      (by rw [eq];exact hold _ hf))
  obtain ⟨a,b,c⟩ := h.recover _ _ _ _ _ _ _ _ (hold _ he) (hold _ hf) ha hb hc
  exact ⟨e,he,f,hf,a,b,c,no⟩

structure Triple (K : Type) where
  u : K
  v : K
  z : K

def level (P : Task K) (i : Triple K) := ∃ d, Focus P i.u i.v i.z d

def chart (P : Task K) (i : Triple K × Triple K) :=
  level P i.1 ∧ level P i.2 ∧ i.1.z=i.2.z ∧ i.1 ≠ i.2

structure Curved (P : Task K) : Prop where
  ab : ∀ i j, level P i → level P j → i.u = j.u → i.v = j.v → i=j
  bc : ∀ i j, level P i → level P j → i.v = j.v → i.z = j.z → i=j
  ca : ∀ i j, level P i → level P j → i.z = j.z → i.u = j.u → i=j
  rise : ∀ i j, chart P i → chart P j → curve Triple.u i = curve Triple.u j → i ≠ j →
    (i.1.v < j.1.v ∧ i.2.v < j.2.v) ∨ (j.1.v < i.1.v ∧ j.2.v < i.2.v)
  fix : ∀ i j p q, chart P i → chart P j → chart P p → chart P q →
    curve Triple.u i = curve Triple.u j → curve Triple.u p = curve Triple.u q →
    i.1.v ≠ j.1.v → curve Triple.v i = curve Triple.v p → curve Triple.v j = curve Triple.v q →
      curve Triple.u i = curve Triple.u p

theorem Curved.avoid (h : Curved P) (bar : Barrier V K) (cage : Cages V K)
    (cp : Supremum K) : Avoid V P := by
  refine Pressure.avoid ?_ cage cp
  intro D R dp rp
  obtain ⟨J,p,ban⟩ := curved bar cage cp D dp
  obtain ⟨ε,hε,rule⟩ := ban (R:K) (OrderedRing.pos_natCast_of_pos _ rp)
  refine ⟨J,p,ε,hε,?_⟩
  intro s t x y Z sz dense gr thin sh gap bd θ hold
  let tag : Quad V → Triple K := fun e => ⟨θ e.a,θ e.b,θ e.c⟩
  let M := vals t tag
  have pts (i : Triple K) (hi : i ∈ M) :
      level P i ∧ i.u ∈ vals s θ ∧ i.v ∈ vals s θ ∧ i.z ∈ vals s θ := by
    obtain ⟨e,he,rfl⟩ := val_in.mp hi
    obtain ⟨a,b,c,_⟩ := gr.g.vertices e he
    exact ⟨⟨_,hold _ he⟩,val_at a,val_at b,val_at c⟩
  have images (i) (hi : i ∈ cross M Triple.z) : chart P i := by
    obtain ⟨q,eq,ne⟩ := select_in hi
    obtain ⟨a,b⟩ := mem_box.mp q
    exact ⟨(pts _ a).1,(pts _ b).1,eq,ne⟩
  obtain ⟨e,he,f,hf,eq,no⟩ := rule sz dense gr thin sh gap bd θ tag Triple.u Triple.v Triple.z
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    ⟨fun i hi => ⟨(pts _ hi).2.1,(pts _ hi).2.2.1⟩,
      fun i hi j hj => h.ab _ _ (pts _ hi).1 (pts _ hj).1⟩
    ⟨fun i hi => ⟨(pts _ hi).2.2.1,(pts _ hi).2.2.2⟩,
      fun i hi j hj => h.bc _ _ (pts _ hi).1 (pts _ hj).1⟩
    ⟨fun i hi => ⟨(pts _ hi).2.2.2,(pts _ hi).2.1⟩,
      fun i hi j hj => h.ca _ _ (pts _ hi).1 (pts _ hj).1⟩
    ⟨fun i hi j hj => h.rise _ _ (images _ hi) (images _ hj),
      fun i hi j hj p hp q hq =>
        h.fix _ _ _ _ (images _ hi) (images _ hj) (images _ hp) (images _ hq)⟩
  exact ⟨e,he,f,hf,congrArg Triple.u eq,congrArg Triple.v eq,congrArg Triple.z eq,no⟩

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.FlatCode.avoid
#print axioms Array101.Abel.Palette.Curved.avoid
