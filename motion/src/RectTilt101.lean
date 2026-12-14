import RectPairAC101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

/-- Countably many shears suffice; the last special case is vertical. -/
def shear (m k : ℝ) : Pt →L[ℝ] Pt :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  X.prod (m • Y - k • X)

theorem shear_inj {m : ℝ} (mp : 0<m) (k : ℝ) :
    Function.Injective (shear m k) := by
  intro p q h
  change (p.1,m*p.2-k*p.1) = (q.1,m*q.2-k*q.1) at h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [a] at b
  exact Prod.ext a (mul_left_cancel₀ mp.ne' (sub_left_inj.mp b))

theorem shear_vol {m : ℝ} (mp : 0<m) (k : ℝ) :
    volume.map (shear m k) = ENNReal.ofReal m⁻¹ • (volume : Measure Pt) := by
  ext S hs
  have mm := (shear m k).continuous.measurable
  rw [Measure.map_apply mm hs,Measure.smul_apply,smul_eq_mul]
  change (volume.prod volume) _ = _ * (volume.prod volume) _
  rw [Measure.prod_apply (mm hs),Measure.prod_apply hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  change volume ((m * ·) ⁻¹' ((· - k*x) ⁻¹' (Prod.mk x ⁻¹' S))) = _
  rw [Real.volume_preimage_mul_left mp.ne',abs_of_pos (inv_pos.mpr mp),
    (measurePreserving_sub_right volume (k*x)).measure_preimage
      (hs.preimage measurable_prodMk_left).nullMeasurableSet]

def tilt (m : ℕ) (j : Option ℤ) : Pt →L[ℝ] Pt :=
  match j with
  | some k => shear m k
  | none => (shear m 0).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem tilt_emb {m : ℕ} (mp : 0<m) (j : Option ℤ) :
    MeasurableEmbedding (tilt m j) := by
  apply (tilt m j).continuous.measurableEmbedding
  have p : 0 < (m:ℝ) := by exact_mod_cast mp
  cases j with
  | some k => exact shear_inj p _
  | none => exact (shear_inj p 0).comp Prod.swap_injective

theorem tilt_vol {m : ℕ} (mp : 0<m) (j : Option ℤ) :
    volume.map (tilt m j) = ENNReal.ofReal (m:ℝ)⁻¹ • (volume : Measure Pt) := by
  have p : 0 < (m:ℝ) := by exact_mod_cast mp
  cases j with
  | some k => exact shear_vol p _
  | none =>
    change (volume.prod volume).map ((shear m 0) ∘ Prod.swap) = _
    rw [← Measure.map_map (shear m 0).continuous.measurable measurable_swap,Measure.prod_swap]
    exact shear_vol p 0

theorem tilt_fit (m : ℕ) {p q : Pt} (h : p.1*q.2=p.2*q.1) :
    ∃ j : Option ℤ, ‖tilt m j p‖ ≤ ‖p‖ ∧ ‖tilt m j q‖ ≤ ‖q‖ := by
  by_cases z : p.1 = 0 ∧ q.1 = 0
  · refine ⟨none,?_,?_⟩
    · change ‖(p.2,(m:ℝ)*p.1-0*p.2)‖ ≤ _
      simp [z.1,Prod.norm_def,Real.norm_eq_abs]
    · change ‖(q.2,(m:ℝ)*q.1-0*q.2)‖ ≤ _
      simp [z.2,Prod.norm_def,Real.norm_eq_abs]
  have slope : ∃ a : ℝ, (m:ℝ)*p.2=a*p.1 ∧ (m:ℝ)*q.2=a*q.1 := by
    by_cases t : p.1 = 0
    · have u : q.1 ≠ 0 := fun e => z ⟨t,e⟩
      refine ⟨(m:ℝ)*q.2/q.1,?_,(div_mul_cancel₀ _ u).symm⟩
      rw [t,zero_mul] at h
      rw [t,(mul_eq_zero.mp h.symm).resolve_right u,mul_zero,mul_zero]
    refine ⟨(m:ℝ)*p.2/p.1,(div_mul_cancel₀ _ t).symm,?_⟩
    field_simp
    linear_combination (m:ℝ)*h
  obtain ⟨a,s,t⟩ := slope
  have ge (v : Pt) (e : (m:ℝ)*v.2=a*v.1) : ‖tilt m (some ⌊a⌋) v‖ ≤ ‖v‖ := by
    change ‖(v.1,(m:ℝ)*v.2-(⌊a⌋:ℝ)*v.1)‖ ≤ _
    simp only [Prod.norm_def,e,← sub_mul,Real.norm_eq_abs,abs_mul]
    have u : |a-(⌊a⌋:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one a]
    exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (abs_nonneg _) u).trans
      (le_max_left _ _))
  exact ⟨some ⌊a⌋,ge p s,ge q t⟩

def box (B : Pt →L[ℝ] Pt) (z : Pt) (r : ℝ) :=
  B ⁻¹' Metric.closedBall (B z) r

theorem tilt_density (μ : Measure Pt) [IsFiniteMeasure μ]
    {m : ℕ} (mp : 0<m) (j : Option ℤ) {L : ℝ} (lp : 0 < L) :
    ∀ᵐ z ∂volume, Tendsto (fun r : ℝ => μ.real (box (tilt m j) z (L*r)) / r^2)
      (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume z).toReal * (m:ℝ)⁻¹ * unitArea * L^2)) := by
  let B := tilt m j
  have p : 0 < (m:ℝ) := by exact_mod_cast mp
  have emb : MeasurableEmbedding B := tilt_emb mp j
  have eq : volume.map B = ENNReal.ofReal (m:ℝ)⁻¹ • (volume : Measure Pt) := tilt_vol mp j
  have : IsLocallyFiniteMeasure (volume.map B) := by
    rw [eq,ENNReal.ofReal]
    change IsLocallyFiniteMeasure (((m:ℝ)⁻¹).toNNReal • (volume : Measure Pt))
    infer_instance
  have diff := emb.ae_map_iff.mp (Besicovitch.ae_tendsto_rnDeriv (μ.map B) (volume.map B))
  have tl : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul L
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos lp hr
  filter_upwards [diff,emb.rnDeriv_map μ volume,μ.rnDeriv_lt_top volume]
    with z hz hid hf
  change Tendsto _ _ (𝓝 ((μ.map B).rnDeriv (volume.map B) (B z))) at hz
  rw [show (μ.map B).rnDeriv (volume.map B) (B z) = _ from hid] at hz
  have h := (((ENNReal.tendsto_toReal hf.ne).comp hz).comp tl).mul_const (m:ℝ)⁻¹
  refine ((h.mul_const unitArea).mul_const (L^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  change (μ.map B (Metric.closedBall (B z) (L*r)) / volume.map B
    (Metric.closedBall (B z) (L*r))).toReal * _ * _ * _ = _
  rw [Measure.map_apply emb.measurable measurableSet_closedBall,eq,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr p).le]
  change μ.real (box B z (L*r)) /
    (_ * volume.real (Metric.closedBall (B z) (L*r))) * _ * _ * _ = _
  have e : Module.finrank ℝ Pt = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  rw [Measure.addHaar_real_closedBall volume _ (mul_pos lp rp).le,e]
  change μ.real (box B z (L*r)) / ((m:ℝ)⁻¹ * ((L*r)^2 * unitArea)) *
    (m:ℝ)⁻¹ * unitArea * L^2 = μ.real (box B z (L*r)) / r^2
  have c := unitArea_pos
  field_simp

theorem tilted_kernel {Y : Type} [MeasurableSpace Y]
    (μ : Measure Pt) [SigmaFinite μ] (κ : Kernel Pt Y) [IsFiniteKernel κ]
    [IsFiniteMeasure (μ ⊗ₘ κ)] {S : Set Y} (hs : MeasurableSet S)
    {m : ℕ} (mp : 0<m) (j : Option ℤ) {L : ℝ} (lp : 0 < L) :
    ∀ᵐ z ∂volume, Tendsto (fun r : ℝ =>
      (μ ⊗ₘ κ).real (box (tilt m j) z (L*r) ×ˢ S) / r^2)
      (𝓝[>] 0) (𝓝 ((κ z).real S * (μ.rnDeriv volume z).toReal * (m:ℝ)⁻¹ * unitArea * L^2)) := by
  let θ := μ.withDensity (fun z => κ z S)
  have eq (T : Set Pt) (mt : MeasurableSet T) : (μ ⊗ₘ κ) (T ×ˢ S) = θ T := by
    unfold θ
    rw [withDensity_apply _ mt,Measure.compProd_apply_prod mt hs]
  have : IsFiniteMeasure θ := ⟨(eq univ MeasurableSet.univ ▸
      (measure_lt_top (μ ⊗ₘ κ) (univ ×ˢ S)) : θ univ < ∞)⟩
  have id : θ.rnDeriv volume =ᵐ[volume] fun z => κ z S * μ.rnDeriv volume z :=
    Measure.rnDeriv_withDensity_left (κ.measurable_coe hs).aemeasurable
      (Eventually.of_forall (fun z => measure_ne_top _ _))
  filter_upwards [tilt_density θ mp j lp,id] with z hz hid
  rw [hid,ENNReal.toReal_mul] at hz
  refine hz.congr fun r => ?_
  unfold box
  rw [Measure.real,Measure.real,eq _ ((tilt m j).continuous.measurable measurableSet_closedBall)]

end
end Rect101.Shift.Cut.Sight.Cloud
