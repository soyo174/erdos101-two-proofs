import PalmPorts101
namespace Array101.OrderCut
open Classical Lean.Grind Aperture101 Array101.Hol
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {V E H K : Type} {t : List E} {r : Row V E} {z : E → H} {s : List H}

theorem complete (t : List E) (sz : ∀e∈t, z e∈s) :
    t.length ≤ total s (fun p => (block t z p).length) := by
  change t.length ≤ total s (fun p => count t (fun e => z e=p))
  simp only [count_total]
  rw [total_flip s t (fun p e => yes (z e=p))]
  rw [show t.length=total t (fun _ => 1) by simp only [total_flat,Nat.mul_one]]
  refine total_mono t fun e he => ?_
  have k := part (F:=fun p => yes (z e=p)) (sz _ he)
  rwa [show yes (z e=z e)=1 from if_pos rfl] at k

theorem proper (t : List E) (hz : ∃e∈t, ∃u∈t, z e≠z u) (p : H) :
    (block t z p).length < t.length := by
  have op := opposite t (fun e => z e=p)
  obtain ⟨e,he,u,hu,n⟩ := hz
  have one : 1≤count t (fun e => ¬z e=p) := by
    change 1 ≤ (select t (fun e => ¬ z e=p)).length
    rcases Classical.em (z e=p) with v|v
    · exact List.length_pos_of_mem (picked.mpr ⟨hu, fun q => n (v.trans q.symm)⟩)
    exact List.length_pos_of_mem (picked.mpr ⟨he,v⟩)
  change count t _ < _
  omega

variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {x y : V → K} {Z : E → K×K}

def sites (t : List E) (Z : E → K×K) := orderSites (Abel.tidy (t.map Z))

def board (r : Row V E) (t : List E) (Z : E → K×K) : Partition V (K×K) :=
  ⟨bank t r.A,bank t r.B,bank t r.C,bank t r.D,sites t Z,sees r t Z,
    fun p => (block t Z p).length⟩

omit [Field K] [OrderedRing K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem site {p : K×K} : p∈sites t Z ↔ ∃e∈t, Z e=p := by
  unfold sites orderSites
  rw [(List.mergeSort_perm ..).mem_iff, Abel.mem_tidy, List.mem_map]

def Lanes (t : List E) (r : Row V E) (x : V → K) :=
  Four (Before x) (bank t r.A) (bank t r.B) (bank t r.C) (bank t r.D)

theorem lane (h : Gap r t x) : Lanes t r x := by
  unfold Lanes
  constructor <;> intro i hi j hj <;>
    obtain ⟨e,he,rfl⟩ := bank_in.mp hi <;>
    obtain ⟨u,hu,rfl⟩ := bank_in.mp hj <;>
    have := h _ he _ hu <;>
    have := h _ hu _ hu <;> grind

omit [Field K] [OrderedRing K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] in
theorem sites_stable (t : List E) (Z : E → K×K) : (sites t Z).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (Abel.clean _)

omit [Field K] [OrderedRing K] in
theorem Lanes.covers (h : Lanes t r x) :
    Covers t r r.A ∧ Covers t r r.B ∧ Covers t r r.C ∧ Covers t r r.D := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he i hi
    have := h.ab _ hi _ (owns he r.B)
    have := h.ac _ hi _ (owns he r.C)
    have := h.ad _ hi _ (owns he r.D)
    unfold Hit; grind
  · intro e he i hi
    have := h.ab _ (owns he r.A) _ hi
    have := h.bc _ hi _ (owns he r.C)
    have := h.bd _ hi _ (owns he r.D)
    unfold Hit; grind
  · intro e he i hi
    have := h.ac _ (owns he r.A) _ hi
    have := h.bc _ (owns he r.B) _ hi
    have := h.cd _ hi _ (owns he r.D)
    unfold Hit; grind
  · intro e he i hi
    have := h.ad _ (owns he r.A) _ hi
    have := h.bd _ (owns he r.B) _ hi
    have := h.cd _ (owns he r.C) _ hi
    unfold Hit; grind

def Realize (P : Family) (r : Row V E) (t : List E) :=
  P (bank t r.A).length (bank t r.B).length (bank t r.C).length (bank t r.D).length t.length

structure Geometry (r : Row V E) (t : List E) (x y : V → K) (Z : E → K×K) : Prop where
  nd : t.Nodup
  ac : Clear t r.A r.C
  bd : Clear t r.B r.D
  order : Lanes t r x
  live : ∀e∈t, ∀i, Hit r e i → On x y (Z e) i
  distinct : ∃e∈t, ∃u∈t, Z e≠Z u

theorem Geometry.legal {P : Family} (g : Geometry r t x y Z)
    (parent : Realize P r t) (child : ∀p∈sites t Z, Realize P r (block t Z p)) :
    (board r t Z).Legal P t.length := by
  have z : Tracks x y (sites t Z) (sees r t Z) := by
    intro p hp i hi
    obtain ⟨e,he,rfl,h⟩ := hi
    exact g.live _ he _ h
  have simp₁ := z.simple g.order
  have sorted₁ := z.sweeps g.order (sites_stable t Z) (sorted _)
  have sz : ∀e∈t, Z e∈sites t Z := fun e he => site.mpr ⟨_,he,rfl⟩
  obtain ⟨A,B,C,D⟩ := g.order.covers
  refine ⟨parent,sites_stable t Z,simp₁,sorted₁,capacity g.nd g.ac,capacity g.nd g.bd,
    complete t sz,fun i _ => proper t g.distinct i,?_,?_,
    fun _ hi => beyond g.nd g.ac g.bd sz simp₁ hi⟩
  · intro i hi
    simp only [board, supported A, supported B, supported C, supported D]
    obtain ⟨e,he,u⟩ := site.mp hi
    have h : e∈block t Z i := picked.mpr ⟨he,u⟩
    have p := Nat.mul_pos (List.length_pos_of_mem (owns h r.A)) (List.length_pos_of_mem (owns h r.B))
    unfold ledger
    omega
  intro i hi
  simp only [board, supported A, supported B, supported C, supported D]
  exact child _ hi

end
end Array101.OrderCut
#print axioms Array101.OrderCut.Geometry.legal
