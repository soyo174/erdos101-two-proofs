import HolonomyStacks101
import EntryTurn101
namespace Array101.Hol.Physical
open Classical Aperture101 CapVal101 CapViewAD101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 2200000
theorem descent_real (V : Type) : Barrier V ℝ := by
  intro D hd
  obtain ⟨N,run⟩ := Array101.Down.exclude V hd 5
  refine ⟨N,?_⟩
  intro m hm U F x y g t size dense h
  obtain ⟨v,sub⟩ := Array101.Down.graph_data g t
  apply run m hm F.toFinset v (sub.trans size)
  · rwa [List.toFinset_card_of_nodup g.nd]
  · exact Aperture101.turn _ g h
end
end Array101.Hol.Physical
#print axioms Array101.Hol.Physical.descent_real
