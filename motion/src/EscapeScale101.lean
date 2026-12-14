import EscapePoly101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

/-- Across a chord on which the derivative is always blind in one
coordinate, that coordinate is constant. No derivative of the
proportionality coefficient is assumed. -/
theorem chord {J : Pt →L[ℝ] E} {k : Pt → ℝ}
    (cv : Convex ℝ U) (hg : ∀ z ∈ U, HasFDerivAt g (k z • J) z)
    (L : E →L[ℝ] ℝ) {x y : Pt} (hx : x ∈ U) (hy : y ∈ U)
    (hL : L (J (y-x)) = 0) : L (g x) = L (g y) := by
  let h := fun t : ℝ => L (g (x + t • (y-x)))
  have dh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt h 0 t := by
    have r := ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    have a := (L.hasFDerivAt.comp _ (hg _ (cv.add_smul_sub_mem hx hy ht))).comp_hasDerivAt t r
    simp only [map_sub] at hL
    simpa [h, Function.comp_def, hL] using a
  have q := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (f := h) (𝕜 := ℝ)
    (fun t ht => (dh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [((dh t ht).hasFDerivAt.hasFDerivWithinAt).fderivWithin
                           (uniqueDiffOn_Icc zero_lt_one t ht)]; simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [h] using q

theorem compare {J : Pt →L[ℝ] E} {k : Pt → ℝ}
    (cv : Convex ℝ U) (op : IsOpen U) (hg : ∀ z ∈ U, HasFDerivAt g (k z • J) z)
    (L : E →L[ℝ] ℝ) {x y : Pt} (hx : x ∈ U) (hy : y ∈ U)
    (hL : L (J (y-x)) = 0) {v : Pt} (nz : L (J v) ≠ 0) :
    k x = k y := by
  let h := fun (z : Pt) (t : ℝ) => L (g (z + t • v))
  have dh (z : Pt) (hz : z ∈ U) : HasDerivAt (h z) (k z * L (J v)) 0 := by
    have r := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
    have a := (L.hasFDerivAt.comp _ (hg (z+(0:ℝ) • v) (by simpa using hz))).comp_hasDerivAt 0 r
    simpa [h,Function.comp_def] using a
  have nb (z : Pt) (hz : z ∈ U) : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ U := by
    have c : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    exact c.continuousAt.eventually (op.eventually_mem (by simpa using hz))
  have eq : h x =ᶠ[𝓝 0] h y := by
    filter_upwards [nb x hx,nb y hy] with t a b
    exact chord cv hg L a b (by simpa using hL)
  exact mul_right_cancel₀ nz ((dh y hy).congr_of_eventuallyEq eq |>.unique (dh x hx)).symm

/-- Scalar multiples of an injective map as first derivative necessarily
have a single common scalar throughout an open convex set. -/
theorem common [FiniteDimensional ℝ E] {J : Pt →L[ℝ] E}
    (inj : Function.Injective J) (cv : Convex ℝ U) (op : IsOpen U)
    (hg : ∀ z ∈ U, ∃ t : ℝ, HasFDerivAt g (t • J) z) :
    ∃ t : ℝ, ∀ z ∈ U, HasFDerivAt g (t • J) z := by
  by_cases non : U.Nonempty
  case neg => exact ⟨0,fun z hz => False.elim (non ⟨z,hz⟩)⟩
  obtain ⟨x,hx⟩ := non
  choose! k hk using hg
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  let R := A.toContinuousLinearMap
  have rv (u : Pt) : R (J u) = u :=
    DFunLike.congr_fun hA u
  refine ⟨k x,fun y hy => ?_⟩
  by_cases same : y = x
  · exact same.symm ▸ hk x hx
  let L := (y-x).2 • ContinuousLinearMap.fst ℝ ℝ ℝ - (y-x).1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have z : L (R (J (y-x))) = 0 := by rw [rv]; simp [L,mul_comm]
  obtain ⟨v,hv⟩ : ∃ v : Pt, L (R (J v)) ≠ 0 := by
    by_contra! h
    have a := h (1,0)
    have b := h (0,1)
    simp [rv,L,sub_eq_zero] at a b
    exact same (Prod.ext b.symm a)
  rw [compare cv op hk (L.comp R) hx hy z hv]
  exact hk y hy
end Mom101.Escape.Jet
