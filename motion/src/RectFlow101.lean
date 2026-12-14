import RectFiber101

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section

variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace J] {P : Fiber A J} {B : ℝ}

/-- The mark may include the actual velocity. D is its predicted
direction times speed at a given center. -/
structure Motion (P : Fiber A J) (B : ℝ) where
  D : J → Pt
  V : J → Pt
  md : Measurable D
  mv : Measurable V
  bd : ∀ j, ‖D j‖ ≤ B
  bv : ∀ j, ‖V j‖ ≤ B
  cap : P.K ≤ B
  leaf : ∀ᵐ a ∂P.ν, (∃ L, LipschitzOnWith L (fun t => P.Γ (a,t)) (Icc 0 1)) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),
      HasDerivAt (fun t => P.Γ (a,t)) (V (P.mark (a,t))) t

/-- Two scalar tests: the observed value, and a value constant on
each entire leaf. They can depend on the blow-up scale. -/
structure Score (A J : Type) [MeasurableSpace A] [MeasurableSpace J] (B : ℝ) where
  a : Pt × J → ℝ
  b : A → ℝ
  ma : Measurable a
  mb : Measurable b
  ba : ∀ p, ‖a p‖ ≤ B
  bb : ∀ i, ‖b i‖ ≤ B

namespace Motion
variable (F : Motion P B) (Z : Zoom) (T : Score A J B) (S : Step A P.K)
omit [MetricSpace A] [BorelSpace A] in
include F in
theorem nonneg : 0 ≤ B := P.hk.trans F.cap

def weight (i : Idx S.N A) :=
  S.base (i.2,hi i) * T.b i.2 / Z.r

def vector (i : Idx S.N A) (t : ℝ) :=
  Z.r⁻¹ • F.V (P.mark (i.2,t))

def adjust (i : A × ℝ) (q : Pt → ℝ) :=
  S.val i * T.b i.1 * q (F.V (P.mark i)) / Z.r^2

theorem adjust_int {q : Pt → ℝ} (mq : Measurable q) (bq : ∀ p, ‖q p‖ ≤ ‖p‖) :
    Integrable (fun i => F.adjust Z T S i q) (law P.ν) := by
  have ms : Measurable (fun i => F.adjust Z T S i q) :=
    (((S.meas.mul (T.mb.comp measurable_fst)).mul (mq.comp (F.mv.comp P.tag))).div_const _)
  apply Integrable.of_bound ms.aestronglyMeasurable (P.K*B*B / ‖Z.r^2‖)
  apply Eventually.of_forall
  intro i
  simp only [adjust,norm_div,norm_mul]
  have h : ‖S.val i‖ ≤ P.K :=
    (Real.norm_of_nonneg (S.range _).1).le.trans (S.range _).2
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul h (T.bb _) (norm_nonneg _) P.hk)
    ((bq _).trans (F.bv _)) (norm_nonneg _)
    (mul_nonneg P.hk F.nonneg)) (norm_nonneg _)

omit [BorelSpace A] in
theorem band {q : Pt → ℝ} (hq : ∀ (r : ℝ) (v : Pt), q (r • v) = r * q v) :
    onBand lo hi (weight Z T S) (fun i t => q (F.vector Z S i t)) =
      split S.N (fun i => F.adjust Z T S i q) := by
  funext i
  by_cases h : i ∈ active S.N A
  · rw [onBand,indicator_of_mem (show i.2 ∈ Ioc (lo i.1) (hi i.1) from h),
      split,indicator_of_mem h,Function.comp_apply,adjust,weight,vector,hq]
    have t : S.val (drop i) = S.base (i.1.2,hi i.1) :=
      S.cell i.1.2 i.1.1.val h
    rw [t]
    unfold drop
    ring
  · rw [onBand,indicator_of_notMem (show i.2 ∉ Ioc (lo i.1) (hi i.1) from h),
      split,indicator_of_notMem h]

def slicedStream : Stream where
  ι := Idx S.N A
  m := pieces S.N P.ν
  fm := inferInstance
  w := weight Z T S
  M := B*B / Z.r
  pos := div_nonneg (mul_self_nonneg B) Z.pos.le
  bw := by
    apply Eventually.of_forall
    intro i
    rw [weight,abs_div,abs_mul,abs_of_pos Z.pos]
    have h := S.range (i.2,hi i)
    rw [abs_of_nonneg h.1]
    exact div_le_div_of_nonneg_right (mul_le_mul (h.2.trans F.cap)
      (T.bb _) (abs_nonneg _) F.nonneg) Z.pos.le
  a := lo
  b := hi
  γ i t := Z.atX (P.Γ (i.2,t))
  v := F.vector Z S
  mγ := Z.mx.comp (P.meas.comp drop_meas)
  orig := Z.mx.comp (P.meas.comp (measurable_snd.prodMk lo_meas))
  dest := Z.mx.comp (P.meas.comp (measurable_snd.prodMk hi_meas))
  nice := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae F.leaf] with i h
    obtain ⟨a,b,c⟩ := indices i
    obtain ⟨⟨L,lip⟩,d⟩ := h
    refine ⟨b,Z.lip (lip.mono (Icc_subset_Icc a c)),?_⟩
    exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc a c) d).mono
      fun _ h => Z.deriv h
  ix := by
    rw [F.band Z T S (q := Prod.fst) (fun _ _ => rfl)]
    exact split_int S.pos (F.adjust_int Z T S measurable_fst norm_fst_le)
  iy := by
    rw [F.band Z T S (q := Prod.snd) (fun _ _ => rfl)]
    exact split_int S.pos (F.adjust_int Z T S measurable_snd norm_snd_le)

def probe (q : Pt → ℝ) (p : Pt × J) := T.a p * q (F.D p.2)

omit [MetricSpace A] [BorelSpace A] in
theorem probe_bound {q : Pt → ℝ} (bq : ∀ p, ‖q p‖ ≤ ‖p‖) (p : Pt × J) :
    ‖F.probe T q p‖ ≤ B * B := by
  rw [probe,norm_mul]
  exact mul_le_mul (T.ba _) ((bq _).trans (F.bd _)) (norm_nonneg _) F.nonneg

omit [MetricSpace A] [BorelSpace A] in
theorem probe_meas {q : Pt → ℝ} (mq : Measurable q) :
    Measurable (F.probe T q) :=
  T.ma.mul (mq.comp (F.md.comp measurable_snd))

def current (Ω : Set Pt) : Leaf Ω (B*B*P.K) where
  s := F.slicedStream Z T S
  X := P.value Z (F.probe T Prod.fst)
  Y := P.value Z (F.probe T Prod.snd)
  ix := P.value_int Z (F.probe_meas T measurable_fst) (F.probe_bound T norm_fst_le)
  iy := P.value_int Z (F.probe_meas T measurable_snd) (F.probe_bound T norm_snd_le)
  bx := P.value_bound Z (mul_self_nonneg B) (F.probe_bound T norm_fst_le)
  byy := P.value_bound Z (mul_self_nonneg B) (F.probe_bound T norm_snd_le)
  p := split S.N (P.coeff Z (F.probe T Prod.fst))
  q := split S.N (P.coeff Z (F.probe T Prod.snd))
  ip := split_int S.pos (P.coeff_int Z (F.probe_meas T measurable_fst) (F.probe_bound T norm_fst_le))
  iq := split_int S.pos (P.coeff_int Z (F.probe_meas T measurable_snd) (F.probe_bound T norm_snd_le))
  px _ := P.represent Z S.pos (F.probe_meas T measurable_fst) (F.probe_bound T norm_fst_le)
  py _ := P.represent Z S.pos (F.probe_meas T measurable_snd) (F.probe_bound T norm_snd_le)

end Motion
end
end Rect101.Shift.Cut
