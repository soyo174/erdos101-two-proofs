import RectPlan101
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section


def tick (N : ℕ) (t : ℝ) : ℝ := (⌈t*N⌉₊:ℝ) / N

theorem tickCell {N : ℕ} (hN : 0 < N) (i : ℕ) {t : ℝ}
    (h : t ∈ Ioc ((i:ℝ)/N) (((i:ℝ)+1)/N)) :
    tick N t = ((i:ℝ)+1)/N := by
  have n : 0 < (N:ℝ) := by positivity
  have u : ⌈t*N⌉₊ = i+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero i)]
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    exact ⟨(div_lt_iff₀ n).mp h.1,(le_div_iff₀ n).mp h.2⟩
  simp [tick,u]

theorem tick_close {N : ℕ} (hN : 0 < N) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    tick N t ∈ Icc (0:ℝ) 1 ∧ |t - tick N t| < 1/(N:ℝ) := by
  have n : 0 < (N:ℝ) := by positivity
  have v : ⌈t * N⌉₊ ≤ N := Nat.ceil_le.mpr
    (by simpa using mul_le_mul_of_nonneg_right h.2 n.le)
  have w : t ≤ tick N t := (le_div_iff₀ n).mpr (Nat.le_ceil _)
  refine ⟨⟨h.1.trans w,(div_le_iff₀ n).mpr ?_⟩,?_⟩
  · simpa using (Nat.cast_le (α := ℝ)).mpr v
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr w),sub_lt_iff_lt_add']
    apply (div_lt_iff₀ n).mpr
    rw [add_mul,div_mul_cancel₀ _ n.ne']
    exact Nat.ceil_lt_add_one (mul_nonneg h.1 n.le)

theorem tick_meas (N : ℕ) : Measurable (tick N) :=
  ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp
    ((Nat.ceil_mono (R := ℝ)).measurable.comp (measurable_id.mul_const (N:ℝ)))).div_const _

def clip (B t : ℝ) := min B (max t 0)

theorem clip_range {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : clip B t ∈ Icc 0 B :=
  ⟨le_min hB (le_max_right _ _),min_le_left _ _⟩

theorem clip_better {B a : ℝ} (ha : a ∈ Icc 0 B) (t : ℝ) :
    |a - clip B t| ≤ |a - t| := by
  have u : |a - max t 0| ≤ |a-t| := by
    simpa only [max_eq_left ha.1] using abs_max_sub_max_le_abs a t 0
  by_cases h : max t 0 ≤ B
  · rwa [clip,min_eq_right h]
  rw [clip,min_eq_left (le_of_not_ge h)]
  refine le_trans ?_ u
  rw [abs_of_nonpos (sub_nonpos.mpr ha.2),abs_of_nonpos
    (sub_nonpos.mpr (ha.2.trans (le_of_not_ge h)))]
  linarith

variable {A : Type} [MetricSpace A]

structure Step (A : Type) [MetricSpace A] (B : ℝ) where
  N : ℕ
  pos : 0 < N
  base : A × ℝ → ℝ
  cont : Continuous base
  range : ∀ z, base z ∈ Icc 0 B

variable {B : ℝ}
def Step.val (s : Step A B) (z : A × ℝ) := s.base (z.1, tick s.N z.2)

theorem Step.cell (s : Step A B) (a : A) (i : ℕ) {t : ℝ}
    (h : t ∈ Ioc ((i:ℝ)/s.N) (((i:ℝ)+1)/s.N)) :
    s.val (a,t) = s.base (a,((i:ℝ)+1)/s.N) := by
  simp only [Step.val,tickCell s.pos i h]

variable [MeasurableSpace A] [BorelSpace A]
theorem Step.meas (s : Step A B) : Measurable s.val :=
  s.cont.measurable.comp (measurable_fst.prodMk ((tick_meas _).comp measurable_snd))

theorem Step.integrable (s : Step A B) {m : Measure (A × ℝ)} [IsFiniteMeasure m] :
    Integrable s.val m := by
  refine (integrable_const B).mono' s.meas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have h : s.val z ∈ Icc 0 B := s.range _
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

variable [CompactSpace A] {m : Measure (A × ℝ)} [IsFiniteMeasure m] [m.WeaklyRegular]
    {θ : A × ℝ → ℝ}

/-- A single common interval partition works simultaneously for every
label. The cap on θ is preserved, including on zero-mass labels. -/
theorem Step.approx (hb : 0 ≤ B) (hθ : Integrable θ m)
    (bθ : ∀ᵐ z ∂m, θ z ∈ Icc 0 B)
    (domain : ∀ᵐ z ∂m, z.2 ∈ Icc (0:ℝ) 1) {ε : ℝ} (ep : 0 < ε) :
    ∃ s : Step A B, (∫ z, |θ z - s.val z| ∂m) ≤ ε := by
  have eq : 0 < ε/2 := half_pos ep
  obtain ⟨g,near,ig⟩ := hθ.exists_boundedContinuous_integral_sub_le eq
  let T := (univ : Set A) ×ˢ Icc (0:ℝ) 1
  have cp : IsCompact T := isCompact_univ.prod isCompact_Icc
  have un := cp.uniformContinuousOn_of_continuous g.continuous.continuousOn
  let d := ε/2 / (m.real univ + 1)
  have dv : 0 < m.real univ + 1 := by linarith [measureReal_nonneg (μ := m) (s := univ)]
  have dp : 0 < d := div_pos eq dv
  obtain ⟨δ,δp,w⟩ := Metric.uniformContinuousOn_iff.mp un _ dp
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt δp
  let s : Step A B := ⟨n+1,Nat.succ_pos _,fun z => clip B (g z),
    continuous_const.min (g.continuous.max continuous_const), fun _ => clip_range hb _⟩
  have small : 1/(s.N:ℝ) < δ := by simpa only [s,Nat.cast_succ] using hn
  refine ⟨s,?_⟩
  have point : ∀ᵐ z ∂m, |θ z - s.val z| ≤ ‖θ z - g z‖ + d := by
    filter_upwards [bθ,domain] with z hz ht
    let y := (z.1,tick s.N z.2)
    have p := tick_close s.pos ht
    have yz : Dist.dist z y < δ := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa only [y,dist_self] using δp)
        (by simpa only [y,Real.dist_eq] using p.2.trans small)
    have t := w z ⟨mem_univ _,ht⟩ y ⟨mem_univ _,p.1⟩ yz
    rw [Real.dist_eq] at t
    exact (clip_better hz (g y)).trans
      ((abs_sub_le _ (g z) _).trans (add_le_add le_rfl t.le))
  have ms : m.real univ * d ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans ?_
    exact (mul_div_cancel₀ _ dv.ne').le
  have e := integral_mono_ae (hθ.sub s.integrable).abs
    ((hθ.sub ig).norm.add (integrable_const d)) point
  rw [integral_add' (hθ.sub ig).norm (integrable_const d), integral_const,smul_eq_mul] at e
  simp only [Pi.sub_apply,Real.norm_eq_abs] at near e
  linarith

theorem Step.sequence (hb : 0 ≤ B) (hθ : Integrable θ m)
    (bθ : ∀ᵐ z ∂m, θ z ∈ Icc 0 B)
    (domain : ∀ᵐ z ∂m, z.2 ∈ Icc (0:ℝ) 1) :
    ∃ s : ℕ → Step A B, Tendsto (fun n => ∫ z, |θ z - (s n).val z| ∂m) atTop (𝓝 0) := by
  choose s hs using fun n => Step.approx hb hθ bθ domain (rad_pos n)
  exact ⟨s,squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) hs rad_null⟩

/-- Push the unscaled step discrepancy forward before choosing the
center. Its total mass is exactly the product-law L¹ error. -/
def stepMeasure (m : Measure (A × ℝ)) (θ : A × ℝ → ℝ) (Γ : A × ℝ → Pt)
    (s : Step A B) : Measure Pt :=
  (m.withDensity (fun z => ENNReal.ofReal |θ z - s.val z|)).map Γ

omit [CompactSpace A] [m.WeaklyRegular] in
theorem step_finite {Γ : A × ℝ → Pt} (s : Step A B)
    (hθ : Integrable θ m) : IsFiniteMeasure (stepMeasure m θ Γ s) := by
  have : IsFiniteMeasure (m.withDensity (fun z => ENNReal.ofReal |θ z - s.val z|)) :=
    isFiniteMeasure_withDensity_ofReal (hθ.sub s.integrable).abs.hasFiniteIntegral
  exact Measure.isFiniteMeasure_map _ Γ

omit [CompactSpace A] [m.WeaklyRegular] in
theorem step_mass {Γ : A × ℝ → Pt} (hΓ : Measurable Γ) (s : Step A B)
    (hθ : Integrable θ m) {J : Set Pt} (hJ : MeasurableSet J) :
    (stepMeasure m θ Γ s).real J = ∫ z in Γ ⁻¹' J, |θ z - s.val z| ∂m := by
  have g : Integrable (fun a => |θ a - s.val a|) m := (hθ.sub s.integrable).abs
  unfold stepMeasure Measure.real
  rw [Measure.map_apply hΓ hJ,withDensity_apply _ (hJ.preimage hΓ),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      g.integrableOn.aestronglyMeasurable]

theorem common_step {Γ : A × ℝ → Pt} (hΓ : Measurable Γ)
    (hb : 0 ≤ B) (hθ : Integrable θ m) (bθ : ∀ᵐ z ∂m, θ z ∈ Icc 0 B)
    (domain : ∀ᵐ z ∂m, z.2 ∈ Icc (0:ℝ) 1) :
    ∃ s : ℕ → Step A B, (∀ j, IsFiniteMeasure (stepMeasure m θ Γ (s j))) ∧
      Tendsto (fun j => (stepMeasure m θ Γ (s j)).real univ) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := Step.sequence hb hθ bθ domain
  refine ⟨s,fun j => step_finite _ hθ,hs.congr' ?_⟩
  exact Eventually.of_forall fun j => by
    dsimp only
    rw [step_mass hΓ (s j) hθ MeasurableSet.univ,preimage_univ,setIntegral_univ]

/-- Endpoint loads may depend on the chosen partition (and can have
unbounded masses), but are fixed before the exceptional set is chosen. -/
theorem partition_centers {Γ : A × ℝ → Pt} (hΓ : Measurable Γ)
    (hb : 0 ≤ B) (hθ : Integrable θ m) (bθ : ∀ᵐ z ∂m, θ z ∈ Icc 0 B)
    (domain : ∀ᵐ z ∂m, z.2 ∈ Icc (0:ℝ) 1)
    (τ : Step A B → Measure Pt) [∀ s, IsFiniteMeasure (τ s)] :
    ∃ s : ℕ → Step A B, ∀ᵐ z ∂volume,
      Calibrated (fun j => stepMeasure m θ Γ (s j)) (fun j => τ (s j)) z := by
  obtain ⟨s,hf,hs⟩ := common_step hΓ hb hθ bθ domain
  exact ⟨s,typical _ _ hs⟩

end
end Rect101.Shift
