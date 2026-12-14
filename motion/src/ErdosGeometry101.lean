import PaletteLast101
import ApertureNimbusImpulse101

/- Erdős #101. The input definition is the original
   FormalConjectures/ErdosProblems/101.lean definition; see EntrySpec101. -/
namespace Erdos101
open EuclideanGeometry Filter Asymptotics

theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) :=
  Aperture101.Motion.Nimbus.via_impulse (Aperture101.Motion.Nimbus.impulse ℕ)

end Erdos101

#check Erdos101.erdos_101
#print axioms Erdos101.erdos_101
