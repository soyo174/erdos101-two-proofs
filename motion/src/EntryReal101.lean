import EntryFinite101
import EntryFrequency101

namespace Entry101
open EuclideanGeometry Filter Asymptotics

/-- Negation of the exact asymptotic target gives a *single* density
denominator valid at arbitrarily large orders and no algebra on the lines. -/
theorem inputs_real
    (h : ¬ ((fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2))) :
    Aperture101.Net.Inputs ℝ² (AffineSubspace ℝ ℝ²) ℝ := by
  obtain ⟨δ,hδ,_,large⟩ := Erdos101Adapter.finiteWitnesses h
  obtain ⟨D,hd⟩ := exists_nat_gt (1/δ)
  have pos : 0 < D := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (one_div_pos.mpr hδ) hd)
  refine of_frequent (δ := δ) pos ((div_lt_iff₀ hδ).mp hd).le ?_
  intro N
  obtain ⟨n,S,hn,hs,fin,cap,big⟩ := large N
  obtain ⟨o,os,ol⟩ := Erdos101Adapter.originalOfSet S fin cap
  exact ⟨o,by rwa [os,hs],by rwa [os,hs,ol]⟩

end Entry101
