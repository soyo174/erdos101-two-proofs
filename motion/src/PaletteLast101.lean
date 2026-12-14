import PaletteAlbum101
import ApertureBeamOne101
namespace Aperture101.Motion.Nimbus
open Filter Asymptotics
noncomputable section
set_option maxHeartbeats 1500000

/-- The sole remaining input here is the conditional-law hitting
lemma for compact empirical panels. All finite parameters are chosen
inside the argument, including the two successive sheet selections. -/
theorem via_impulse (hi : Impulse ℕ) :
    ((fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2)) :=
  Beacon.via_one (Burst.Meter.opening_of_dispersion (Array101.Abel.realExclude ℕ)
    (Entry101.cages ℕ ℝ) (Array101.Hol.Physical.descent_real ℕ) Entry101.real_supremum
    (dispersion_of_impulse hi))

end
end Aperture101.Motion.Nimbus

#check Aperture101.Motion.Nimbus.via_impulse
#print axioms Aperture101.Motion.Nimbus.via_impulse
