import Mathlib.Algebra.Order.Archimedean.Real.Basic
import AperturePin101

namespace Entry101

/-- Completeness in the exact predicate interface of AperturePin101. -/
theorem real_supremum : Aperture101.Supremum ℝ := by
  intro p h k
  let X : Set ℝ := p
  have nonempty : X.Nonempty := h
  have bdd : BddAbove X := k
  exact ⟨sSup X, fun _ d => le_csSup bdd d,
    fun _ high => csSup_le nonempty (fun _ hu => high _ hu)⟩

end Entry101
