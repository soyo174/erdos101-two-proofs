import Descent101
namespace Array101.Down
open Classical CapVal101 CapViewAD101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} {U : List V} {F : List (Quad V)} {Y : V → XYZ → ℝ}

theorem graph_data (g : FrameGraph U F Y) (thin : ThinLines U Y) :
    Valid F.toFinset ∧ (vert F.toFinset).card ≤ U.length := by
  have mem : ∀ i ∈ vert F.toFinset, i ∈ U := by
    intro i hi
    simp only [vert,Finset.mem_union] at hi
    rcases hi with ((a|b)|c)|d
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp a
      exact (g.g.vertices e (List.mem_toFinset.mp he)).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp b
      exact (g.g.vertices e (List.mem_toFinset.mp he)).2.1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp c
      exact (g.g.vertices e (List.mem_toFinset.mp he)).2.2.1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp d
      exact (g.g.vertices e (List.mem_toFinset.mp he)).2.2.2
  have sub : vert F.toFinset ⊆ U.toFinset := fun i h => List.mem_toFinset.mpr (mem i h)
  exact ⟨valid_of g thin mem (fun _ h => List.mem_toFinset.mp h),
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)⟩
end
end Array101.Down
