import ApertureBeamSource101
import ApertureBeamPlaces101
import EntryInterfaces101
import EntryRelabel101
namespace Aperture101.Motion.Beacon
open Filter Asymptotics
noncomputable section
set_option maxHeartbeats 1500000

/-- Indexed geometric extraction suffices, even without a uniform strong constant for
the second application. The old source can be a general dense family, not necessarily
a family of strong tables. -/
theorem real_one (V:Type) (o:OpeningOne V ℝ) (R:ℝ) (D:ℕ) (rp:0≤R) (dp:0<D)
    (h:Dense (V:=V) R D (fun _ _ _ _=>True)):False:=
  one (Array101.Abel.realExclude V) (Entry101.cages V ℝ)
    (Array101.Hol.Physical.descent_real V) Entry101.real_supremum real_arithmetic
    o R D rp dp h

/-- Conditional on a single double-scale geometric cover extraction. -/
theorem via_one (o:OpeningOne ℕ ℝ):
    ((fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2)):=by
  by_contra bad
  obtain ⟨d,A,dp,_,h⟩:=Entry101.entrance (Entry101.reindex (Entry101.inputs_real bad))
  apply real_one ℕ o (A:ℝ) (2*d) (Nat.cast_nonneg A) (by omega)
  intro n
  obtain ⟨s,t,X,Y,W,a,b,_,c⟩:=h n
  exact ⟨s,t,X,Y,W,a,b,by simpa only [pow_two] using c,trivial⟩

end
end Aperture101.Motion.Beacon
