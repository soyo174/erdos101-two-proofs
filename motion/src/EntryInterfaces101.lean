import AbelActual101
import EntryBarrier101
import OrderedCage101
import EntryReal101
import EntrySupremum101

namespace Entry101

/-- All four analytic/geometry inputs at the real field, for arbitrary labels.
No statement about the existence of a coherent family or a terminal obstruction. -/
theorem real_interfaces (V : Type) :
    Array101.Abel.NoCode V ℝ ∧ Array101.Hol.Physical.Cages V ℝ ∧
    Array101.Hol.Physical.Barrier V ℝ ∧ Aperture101.Supremum ℝ :=
  ⟨Array101.Abel.realExclude V, cages V ℝ, Array101.Hol.Physical.descent_real V,
   real_supremum⟩

end Entry101

