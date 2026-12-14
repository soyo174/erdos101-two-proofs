import RectCharts101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

def incline (m : ℕ) (j : Bool × ℤ) : Pt →L[ℝ] Pt :=
  if j.1 then (shear m j.2).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) else shear m j.2

theorem incline_emb {m : ℕ} (mp : 0<m) (j : Bool × ℤ) :
    MeasurableEmbedding (incline m j) := by
  apply (incline m j).continuous.measurableEmbedding
  have p : 0 < (m:ℝ) := by exact_mod_cast mp
  unfold incline
  split
  · exact (shear_inj p _).comp Prod.swap_injective
  · exact shear_inj p _

theorem incline_vol {m : ℕ} (mp : 0<m) (j : Bool × ℤ) :
    volume.map (incline m j) = ENNReal.ofReal (m:ℝ)⁻¹ • (volume : Measure Pt) := by
  have p : 0 < (m:ℝ) := by exact_mod_cast mp
  unfold incline
  split
  · change (volume.prod volume).map ((shear m j.2) ∘ Prod.swap) = _
    rw [← Measure.map_map (shear m j.2).continuous.measurable measurable_swap,Measure.prod_swap]
    exact shear_vol p _
  · exact shear_vol p _

theorem incline_density (μ : Measure Pt) [IsFiniteMeasure μ]
    {m : ℕ} (mp : 0<m) (j : Bool × ℤ) {L : ℝ} (lp : 0 < L) :
    ∀ᵐ z ∂volume, Tendsto (fun r : ℝ => μ.real (box (incline m j) z (L*r)) / r^2)
      (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume z).toReal * (m:ℝ)⁻¹ * unitArea * L^2)) := by
  let B := incline m j
  have p : 0 < (m:ℝ) := by exact_mod_cast mp
  have emb : MeasurableEmbedding B := incline_emb mp j
  have eq : volume.map B = ENNReal.ofReal (m:ℝ)⁻¹ • (volume : Measure Pt) := incline_vol mp j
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

theorem inclined_kernel {Y : Type} [MeasurableSpace Y]
    (μ : Measure Pt) [SigmaFinite μ] (κ : Kernel Pt Y) [IsFiniteKernel κ]
    [IsFiniteMeasure (μ ⊗ₘ κ)] {S : Set Y} (hs : MeasurableSet S)
    {m : ℕ} (mp : 0<m) (j : Bool × ℤ) {L : ℝ} (lp : 0 < L) :
    ∀ᵐ z ∂volume, Tendsto (fun r : ℝ =>
      (μ ⊗ₘ κ).real (box (incline m j) z (L*r) ×ˢ S) / r^2)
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
  filter_upwards [incline_density θ mp j lp,id] with z hz hid
  rw [hid,ENNReal.toReal_mul] at hz
  refine hz.congr fun r => ?_
  unfold box
  rw [Measure.real,Measure.real,eq _ ((incline m j).continuous.measurable measurableSet_closedBall)]

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

variable (η : Measure (A × A)) [IsFiniteMeasure η] (ρ : Kernel Pt (A × A)) [IsFiniteKernel ρ]
  (e : volume ⊗ₘ ρ = η.map (fun i => (D.rank (D.point i),i)))
  {C : ℝ} (cp : 0<C) (pair : η ≤ ENNReal.ofReal C • D.ν.prod D.ν)


include e cp pair in
theorem axial_tests (κ : Kernel Pt A) [IsFiniteKernel κ]
    (ke : D.passage.fst ⊗ₘ κ = D.passage)
    {m : ℕ} (mp : 0<m) (j : Bool × ℤ) (n : ℕ)
    {S T : Set A} (hs : MeasurableSet S) (ht : MeasurableSet T) :
    ∀ᵐ z ∂volume, (ρ z).restrict (D.mask (incline m j) n) (S ×ˢ T) ≤
      ((D.toll C z * ENNReal.ofReal (m:ℝ)⁻¹) • (κ z).prod (κ z)) (S ×ˢ T) := by
  have ft : IsFiniteMeasure (volume ⊗ₘ ρ) := by rw [e]; infer_instance
  have f := inclined_kernel volume ρ ((hs.prod ht).inter (D.mask_ms (incline m j) n)) mp j one_pos
  have lp : 0 < (D.K:ℝ)+2 := by positivity
  have g := inclined_kernel D.passage.fst κ hs mp j lp
  have k := inclined_kernel D.passage.fst κ ht mp j lp
  filter_upwards [f,g,k,Measure.rnDeriv_self (volume : Measure Pt)] with z a b d eq
  simp only [one_pow,one_mul,eq,ENNReal.toReal_one,mul_one] at a
  rw [ke] at b d
  have u := le_of_tendsto_of_tendsto a ((b.const_mul C).mul d) (by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0<1/(n+1:ℝ))] with r hr
    exact D.raw_box η ρ e cp pair hs ht (incline m j) z hr.1 hr.2)
  rw [Measure.restrict_apply (hs.prod ht),Measure.smul_apply,smul_eq_mul,Measure.prod_prod]
  have c := unitArea_pos
  have p : 0<(m:ℝ) := by exact_mod_cast mp
  unfold toll
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ z) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (κ z) S),
    ← ENNReal.ofReal_toReal (measure_ne_top (κ z) T),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ c]
  simp only [Measure.real] at u
  apply le_of_mul_le_mul_right _ (inv_pos.mpr p)
  linarith only [u]


end
end Rect101.Shift.Cut.Sight.Cloud
