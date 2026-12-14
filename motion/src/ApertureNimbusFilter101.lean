import ApertureFoyerDiffuse101
import EntryInterfaces101
import RectCloud101
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}

/-- The exact filter selected by the finite combinatorial germ, not a new subsequence. -/
def asFilter (A : Ultra) : Filter ℕ where
  sets := {s | A.p (· ∈ s)}
  univ_sets := A.all (fun _ => trivial)
  sets_of_superset := fun p q => A.more p (fun _ h => q h)
  inter_sets := fun p q => A.both p q

theorem eventual_iff (P : ℕ → Prop) : (∀ᶠ n in asFilter A, P n) ↔ A.p P := Iff.rfl

instance (A : Ultra) : (asFilter A).NeBot := by
  constructor
  intro h
  have b : (∅ : Set ℕ) ∈ asFilter A := by rw [h]; simp
  exact A.no b

def ultra (A : Ultra) : Ultrafilter ℕ := by
  refine ⟨asFilter A, inferInstance, ?_⟩
  intro g gn le s p
  rcases A.side (· ∈ s) with good | bad
  · exact good
  have q : sᶜ ∈ g := le (show sᶜ ∈ asFilter A from bad)
  obtain ⟨i,h,k⟩ := Filter.nonempty_of_mem (Filter.inter_mem p q)
  exact (k h).elim

theorem limit_ultra (A : Ultra) {L : Type} [TopologicalSpace L] [CompactSpace L]
    (f : ℕ → L) : ∃ x, Tendsto f (asFilter A) (𝓝 x) := by
  obtain ⟨x,_,h⟩ := IsCompact.ultrafilter_le_nhds' isCompact_univ
    (Ultrafilter.map f (ultra A)) univ_mem
  rw [Ultrafilter.coe_map] at h
  exact ⟨x,h⟩

end
end Aperture101.Motion.Nimbus
