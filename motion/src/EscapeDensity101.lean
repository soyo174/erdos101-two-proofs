import EscapeCover101
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

open scoped MeasureTheory
theorem scale (v : I → Pt) (w : J → Pt) (y : Pt) {d : ℝ} (hd : 0 < d) :
    volume.real (closedBall y (size v w*d)) =
      (size v w)^Module.finrank ℝ Pt * volume.real (closedBall (0:Pt) d) := by
  rw [measureReal_def,measureReal_def,
    Measure.addHaar_closedBall volume _ (mul_pos (size_pos v w) hd).le,
    Measure.addHaar_closedBall volume _ hd.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (mul_pos (size_pos v w) hd).le _),
    ENNReal.toReal_ofReal (pow_nonneg hd.le _), mul_pow,mul_assoc]

variable {B : Set Pt}

theorem Rays.fill (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (cp : IsCompact (closure S)) (h : ∀ i j, Cross (v i) (w j))
    (r : Rays Ω S v) (s : Rays Ω S w) (non : (Ω ∩ S).Nonempty)
    (m : MeasurableSet B) (su : S ⊆ B) (fin : volume B ≠ ∞) :
    ∀ᵐ y ∂volume, y ∈ Ω → y ∈ B := by
  let b : Pt → ℝ := B.indicator (fun _ => (1:ℝ))
  have ib : Integrable b := (integrable_indicator_iff m).mpr (integrableOn_const fin)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume
    ib.locallyIntegrable 1] with y hy yo
  by_contra ny
  have q : ∀ᶠ d in 𝓝[>] (0:ℝ), y ∈ closedBall y (1 * (size v w*d)) := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact mem_closedBall_self (by simpa using (mul_pos (size_pos v w) hd).le)
  have s0 : Tendsto (fun d : ℝ => size v w*d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (show Tendsto (fun d:ℝ => d) (𝓝 0) (𝓝 0) from tendsto_id)).const_mul (size v w)
  have s1 : Tendsto (fun d : ℝ => size v w*d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ s0 ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact mul_pos (size_pos v w) hd
  have tend := hy (fun _ => y) (fun d : ℝ => size v w*d) s1 q
  let K := (size v w)^Module.finrank ℝ Pt * weight v w
  have t0 := tend.const_mul K
  rw [mul_zero] at t0
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds yo)
  have e := s0.eventually (gt_mem_nhds hδ)
  have ps : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,small,thin⟩ := (ps.and (e.and
    (t0.eventually (gt_mem_nhds zero_lt_one)))).exists
  have po : 0 < d := hd
  let A := closedBall y (size v w*d)
  have co : A ⊆ Ω := (closedBall_subset_closedBall small.le).trans hsub
  obtain ⟨z,hz,dz⟩ := Metric.mem_closure_iff.mp (r.dense op conn cp h s non yo) d po
  have bound := pay h z (B := B ∩ A) (ne_top_of_le_ne_top fin (measure_mono inter_subset_left))
    (r.second s m su hz po (by rwa [dist_comm]) co)
  have up : volume.real A ≤ K * volume.real (B ∩ A) := by
    unfold K A
    rw [scale v w y po, mul_assoc]
    exact mul_le_mul_of_nonneg_left bound (pow_nonneg (size_pos v w).le _)
  have pA : 0 < volume.real A := ENNReal.toReal_pos
    (measure_closedBall_pos volume y (mul_pos (size_pos v w) po)).ne'
    ((isCompact_closedBall _ _).measure_lt_top).ne
  have ab : (⨍ x in A, ‖b x - b y‖) = volume.real (B ∩ A) / volume.real A := by
    rw [average_eq]
    have eq : (fun x => ‖b x - b y‖) = b := by
      ext x
      by_cases hx : x ∈ B <;> simp [b,ny,hx]
    rw [eq,measureReal_restrict_apply_univ]
    unfold b
    rw [integral_indicator m,setIntegral_const,measureReal_restrict_apply m]
    simp [div_eq_inv_mul]
  change K * (⨍ x in A, ‖b x - b y‖) < 1 at thin
  rw [ab,← mul_div_assoc,div_lt_iff₀ pA,one_mul] at thin
  exact thin.not_ge up

end Mom101.Escape
