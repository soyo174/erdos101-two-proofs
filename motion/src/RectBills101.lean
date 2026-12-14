import RectFlow101

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section

variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace J] {P : Fiber A J} {B : ℝ}

namespace Motion
variable (F : Motion P B) (Z : Zoom) (T : Score A J B) (S : Step A P.K)
variable {Ω : Set Pt} {δ : ℝ}

def Near (P : Fiber A J) (Z : Zoom) (T : Score A J B) (δ : ℝ) :=
  ∀ᵐ i ∂law P.ν, P.Γ i ∈ Metric.closedBall Z.z Z.r → P.θ i ≠ 0 →
    |T.a (Z.atX (P.Γ i),P.mark i) - T.b i.1| ≤ δ

def safe (P : Fiber A J) (Z : Zoom) (T : Score A J B)
    {N : ℕ} (i : Path N A) :=
  if split N P.θ i = 0 then T.b i.1.2 else T.a (Z.atX (P.Γ (drop i)),P.mark (drop i))

omit [BorelSpace A] in
theorem scalar_eq {q : Pt → ℝ} (i : Path S.N A) :
    Z.r^2 * split S.N (P.coeff Z (F.probe T q)) i =
      split S.N P.θ i * safe P Z T i * q (F.D (P.mark (drop i))) := by
  by_cases ha : i ∈ active S.N A
  · simp only [safe,split,indicator_of_mem ha,Function.comp_apply,Fiber.coeff,probe]
    rw [mul_div_cancel₀ _ ((sq_pos_of_pos Z.pos).ne')]
    by_cases h : P.θ (drop i) = 0
    · simp only [h,zero_mul]
    · rw [if_neg h,mul_assoc]
  · simp only [split,indicator_of_notMem ha,mul_zero,zero_mul]

omit [BorelSpace A] in
theorem piece_eq {q : Pt → ℝ} (hq : ∀ (r : ℝ) (v : Pt), q (r • v) = r * q v)
    (i : Path S.N A) :
    Z.r^2 * onBand lo hi (weight Z T S) (fun i t => q (F.vector Z S i t)) i =
      split S.N S.val i * T.b i.1.2 * q (F.V (P.mark (drop i))) := by
  rw [F.band Z T S hq]
  by_cases ha : i ∈ active S.N A
  · simp only [split,indicator_of_mem ha,Function.comp_apply,adjust]
    rw [mul_div_cancel₀ _ ((sq_pos_of_pos Z.pos).ne')]
    rfl
  · simp only [split,indicator_of_notMem ha,mul_zero,zero_mul]

omit [BorelSpace A] in
theorem dir_eq (i : Path S.N A) :
    split S.N P.θ i * ‖F.D (P.mark (drop i)) - F.V (P.mark (drop i))‖ =
      split S.N (fun t => P.θ t * ‖F.D (P.mark t) - F.V (P.mark t)‖) i := by
  by_cases ha : i ∈ active S.N A
  · simp only [split,indicator_of_mem ha,Function.comp_apply]
  · simp only [split,indicator_of_notMem ha,zero_mul]

omit [BorelSpace A] in
theorem cut_eq (i : Path S.N A) :
    |split S.N P.θ i - split S.N S.val i| =
      split S.N (fun t => |P.θ t - S.val t|) i := by
  by_cases ha : i ∈ active S.N A
  · simp only [split,indicator_of_mem ha,Function.comp_apply]
  · simp only [split,indicator_of_notMem ha,sub_zero,abs_zero]

omit [MetricSpace A] [BorelSpace A] in
theorem direction_int :
    Integrable (fun t => P.θ t * ‖F.D (P.mark t) - F.V (P.mark t)‖) (law P.ν) := by
  apply P.total.mul_bdd (((F.md.comp P.tag).sub (F.mv.comp P.tag)).norm.aestronglyMeasurable)
  exact Eventually.of_forall fun t => (Real.norm_of_nonneg (norm_nonneg _)).le.trans
    ((norm_sub_le _ _).trans (add_le_add (F.bd (P.mark t)) (F.bv (P.mark t))))

def calibrated (hs : MeasurableSet Ω) (hΩ : Ω ⊆ Metric.closedBall Z.o 1)
    (hd : 0 ≤ δ) (hn : Near P Z T δ) :
    Calibration (F.current Z T S Ω) Z.r B δ where
  θ := split S.N P.θ
  θ' := split S.N S.val
  V i := F.V (P.mark (drop i))
  D i := F.D (P.mark (drop i))
  a := safe P Z T
  b i := T.b i.1.2
  mass := (split_int S.pos P.total).integrableOn
  dir := by
    change Integrable (fun i : Path S.N A => split S.N P.θ i *
      ‖F.D (P.mark (drop i)) - F.V (P.mark (drop i))‖) _
    simp only [F.dir_eq S]
    exact (split_int S.pos F.direction_int).integrableOn
  cut := (Integrable.abs ((split_int S.pos P.total).sub
      (split_int S.pos S.integrable))).integrableOn
  good := by
    have ne := (ae_restrict_iff' active_meas).mp
      ((preserve P.ν S.pos).quasiMeasurePreserving.ae hn)
    apply (ae_restrict_iff' (hs.preimage (F.current Z T S Ω).s.mγ)).mpr
    filter_upwards [ne] with i ei
    intro hi
    refine ⟨indicator_nonneg (fun x _ => (P.limit (drop x)).1) i,
      ?_, T.bb _, F.bv _, ?_, F.scalar_eq Z T S (q := Prod.fst) i,
      F.scalar_eq Z T S (q := Prod.snd) i,
      F.piece_eq Z T S (q := Prod.fst) (fun _ _ => rfl) i,
      F.piece_eq Z T S (q := Prod.snd) (fun _ _ => rfl) i⟩
    · unfold safe
      split_ifs
      · exact T.bb _
      · exact T.ba _
    · unfold safe
      split_ifs with h
      · rwa [sub_self,abs_zero]
      · have a : i ∈ active S.N A := by
          by_contra e
          exact h (indicator_of_notMem e _)
        exact ei a (Z.preball hΩ hi) (by
          intro u; exact h ((indicator_of_mem a (P.θ ∘ drop)).trans u))


def terminal (P : Fiber A J) (S : Step A P.K) (t : Idx S.N A → ℝ) (i : Idx S.N A) :=
  P.Γ (i.2,t i)

def ends (P : Fiber A J) (S : Step A P.K) : Measure Pt :=
  (pieces S.N P.ν).map (terminal P S lo) + (pieces S.N P.ν).map (terminal P S hi)

instance (P : Fiber A J) (S : Step A P.K) : IsFiniteMeasure (ends P S) := by
  unfold ends
  infer_instance

theorem tips_bill (hΩ : Ω ⊆ Metric.closedBall Z.o 1) :
    (F.current Z T S Ω).s.m.real ((F.current Z T S Ω).s.P ⁻¹' Ω) +
      (F.current Z T S Ω).s.m.real ((F.current Z T S Ω).s.Q ⁻¹' Ω) ≤
      (ends P S).real (Metric.closedBall Z.z Z.r) := by
  have t {f : Idx S.N A → ℝ} (mf : Measurable f) :
      Measurable (terminal P S f) := P.meas.comp (measurable_snd.prodMk mf)
  unfold ends Measure.real
  rw [Measure.add_apply,ENNReal.toReal_add (by finiteness) (by finiteness),
    Measure.map_apply (t lo_meas) measurableSet_closedBall,
    Measure.map_apply (t hi_meas) measurableSet_closedBall]
  exact add_le_add (measureReal_mono (fun _ h => Z.preball hΩ h))
    (measureReal_mono (fun _ h => Z.preball hΩ h))

theorem windowed (hs : MeasurableSet Ω) (hΩ : Ω ⊆ Metric.closedBall Z.o 1)
    {f : A × ℝ → ℝ} (hf : Integrable f (law P.ν)) (hf' : ∀ i, 0 ≤ f i) :
    (∫ i, split S.N f i ∂(F.current Z T S Ω).window) ≤
      ∫ i in P.Γ ⁻¹' Metric.closedBall Z.z Z.r, f i ∂law P.ν := by
  change (∫ i in drop ⁻¹' (P.Γ ⁻¹' (Z.atX ⁻¹' Ω)), split S.N f i ∂clock S.N P.ν) ≤ _
  rw [split_window S.pos hf ((hs.preimage Z.mx).preimage P.meas)]
  exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hf')
    (Eventually.of_forall fun _ h => Z.preball hΩ h)

omit [MetricSpace A] [BorelSpace A] in
theorem image (P : Fiber A J) (Z : Zoom)
    {f : J → ℝ} {L : ℝ} (mf : Measurable f) (bf : ∀ j, ‖f j‖ ≤ L) (l : 0 ≤ L) :
    (∫ i in P.Γ ⁻¹' Metric.closedBall Z.z Z.r, P.θ i * f (P.mark i) ∂law P.ν) =
      ∫ w in Metric.closedBall Z.z Z.r, ∫ j, f j ∂P.β w := by
  let E := Metric.closedBall Z.z Z.r
  let t := (Prod.fst ⁻¹' E : Set (Pt × J)).indicator (fun p => f p.2)
  have mt : Measurable t :=
    (mf.comp measurable_snd).indicator (measurableSet_closedBall.preimage measurable_fst)
  have bt : ∀ p, ‖t p‖ ≤ L := fun p => by
    by_cases h : p.1 ∈ E
    · simpa [t,h] using bf p.2
    · simpa [t,h] using l
  rw [← integral_indicator (measurableSet_closedBall.preimage P.meas),
    ← integral_indicator measurableSet_closedBall]
  refine Eq.trans ?_ ((P.change mt bt).symm.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun i => by
      by_cases h : P.Γ i ∈ E <;> (unfold E at h; simp [t,E,h])
  · apply integral_congr_ae
    exact Eventually.of_forall fun i => by
      by_cases h : i ∈ E <;> (unfold E at h; simp [t,E,h])

variable (hs : MeasurableSet Ω) (hΩ : Ω ⊆ Metric.closedBall Z.o 1)
    (hd : 0 ≤ δ) (hn : Near P Z T δ)

theorem cut_bill :
    (∫ i, (F.calibrated Z T S hs hΩ hd hn).partition i ∂(F.current Z T S Ω).window) ≤
      (stepMeasure (law P.ν) P.θ P.Γ S).real (Metric.closedBall Z.z Z.r) := by
  rw [step_mass P.meas S P.total measurableSet_closedBall]
  change (∫ i : Path S.N A, |split S.N P.θ i - split S.N S.val i|
    ∂(F.current Z T S Ω).window) ≤ _
  simp only [cut_eq S]
  exact F.windowed Z T S hs hΩ (P.total.sub S.integrable).abs (fun _ => abs_nonneg _)

theorem dir_bill :
    (∫ i, (F.calibrated Z T S hs hΩ hd hn).discrepancy i ∂(F.current Z T S Ω).window) ≤
      ∫ w in Metric.closedBall Z.z Z.r, ∫ j, ‖F.D j - F.V j‖ ∂P.β w := by
  change (∫ i : Path S.N A, split S.N P.θ i * ‖F.D (P.mark (drop i)) - F.V (P.mark (drop i))‖
    ∂(F.current Z T S Ω).window) ≤ _
  simp only [F.dir_eq S]
  refine (F.windowed Z T S hs hΩ F.direction_int
    (fun i => mul_nonneg (P.limit i).1 (norm_nonneg _))).trans_eq ?_
  exact image P Z (F.md.sub F.mv).norm (fun j =>
    (Real.norm_of_nonneg (norm_nonneg _)).le.trans
      ((norm_sub_le _ _).trans (add_le_add (F.bd j) (F.bv j)))) (add_nonneg F.nonneg F.nonneg)

theorem mass_bill :
    (∫ i, (F.calibrated Z T S hs hΩ hd hn).θ i ∂(F.current Z T S Ω).window) ≤
      (P.K * diskUnit) * Z.r^2 := by
  refine (F.windowed Z T S hs hΩ P.total (fun i => (P.limit i).1)).trans ?_
  have e := image P Z (measurable_const (a := (1:ℝ))) (L := 1) (fun _ => le_of_eq norm_one)
    zero_le_one
  simp only [mul_one,integral_const,smul_eq_mul] at e
  rw [e]
  have i : Integrable (fun w => (P.β w).real univ) := by
    have u := P.integrate (measurable_const (a := (1:ℝ))) (L := 1)
      (fun _ => le_of_eq norm_one)
    simpa only [integral_const,smul_eq_mul,mul_one] using u
  refine (integral_mono_ae i.integrableOn (integrableOn_const (C := P.K)
    (measure_closedBall_lt_top.ne)) (ae_restrict_of_ae P.mass)).trans_eq ?_
  rw [setIntegral_const,diskArea Z.z Z.pos.le,smul_eq_mul]
  ring

def focus (z o : Pt) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (n : ℕ) : Zoom :=
  ⟨z,o,r n,hr n⟩

def plan (F : Motion P B) (S : ℕ → Step A P.K)
    {z o : Pt} {r δ ε : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (T : ℕ → Score A J B)
    (hs : MeasurableSet Ω) (hΩ : Ω ⊆ Metric.closedBall o 1)
    (hd : ∀ n, 0 ≤ δ n) (sd : Tendsto δ atTop (𝓝 0))
    (hn : ∀ n, Near P (focus z o r hr n) (T n) (δ n))
    (se : Tendsto ε atTop (𝓝 0))
    (e : ∀ n, (∫ w in Metric.closedBall z (r n), ∫ j, ‖F.D j - F.V j‖ ∂P.β w) =
      ε n * r n^2) :
    Plan Ω (B*B*P.K) (fun k => stepMeasure (law P.ν) P.θ P.Γ (S k))
      (fun k => ends P (S k)) z r where
  family k n := F.current (focus z o r hr n) (T n) (S k) Ω
  sameX _ _ := rfl
  sameY _ _ := rfl
  A := P.K * diskUnit
  B := B
  δ := δ
  ε := ε
  hb := F.nonneg
  hd := hd
  hr := hr
  sd := sd
  se := se
  c k n := F.calibrated _ _ (S k) hs hΩ (hd n) (hn n)
  hM _ n := by
    change r n * (B * B / r n) ≤ 2 * B * B
    rw [mul_div_cancel₀ _ (hr n).ne']
    nlinarith [sq_nonneg B]
  mass k n := F.mass_bill _ _ (S k) hs hΩ (hd n) (hn n)
  dir k n := (F.dir_bill _ _ (S k) hs hΩ (hd n) (hn n)).trans_eq (e n)
  cut k n := F.cut_bill _ _ (S k) hs hΩ (hd n) (hn n)
  ends k n := F.tips_bill (focus z o r hr n) (T n) (S k) hΩ

end Motion
end
end Rect101.Shift.Cut
