import RectUniform101
namespace Rect101.Shift.Cut.Sight
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
open Sweep

/-- Geometry before the quantile change of variables. -/
structure Cloud (A : Type) [MetricSpace A] [MeasurableSpace A] where
  ν : Measure A
  prob : IsProbabilityMeasure ν
  x : C(A,ℝ)
  y : A → ℝ
  my : Measurable y
  vert : ∀ x₀ : ℝ, ν {a | x a = x₀} = 0
  zero : ∀ s t : ℝ, ν {a | y a = s * x a + t} = 0
  K : ℝ≥0
  big : 1 ≤ (K:ℝ)
  bound : ∀ a, |x a| ≤ K

attribute [instance] Cloud.prob
namespace Cloud
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

def cross (i : A × A) : ℝ := (D.y i.2 - D.y i.1) / (D.x i.2 - D.x i.1)
def point (i : A × A) : Pt := move (D.x i.1) (D.y i.1) (D.cross i)
def row (a : A) (b : A) := D.cross (a,b)
def freq (a : A) := D.ν.map (D.row a)

theorem mx : Measurable D.x := D.x.continuous.measurable

theorem mc : Measurable D.cross :=
  ((D.my.comp measurable_snd).sub (D.my.comp measurable_fst)).div
    ((D.mx.comp measurable_snd).sub (D.mx.comp measurable_fst))

theorem mp : Measurable D.point :=
  D.mc.prodMk ((D.my.comp measurable_fst).sub (D.mc.mul (D.mx.comp measurable_fst)))

theorem mr (a : A) : Measurable (D.row a) := D.mc.comp measurable_prodMk_left

instance (a : A) : IsProbabilityMeasure (D.freq a) :=
  Measure.isProbabilityMeasure_map (D.mr a).aemeasurable

omit [BorelSpace A] in
theorem differ (a : A) : ∀ᵐ b ∂D.ν, D.x b ≠ D.x a := by
  simpa only [ae_iff,not_not] using D.vert (D.x a)

instance (a : A) : NullSingletonClass (D.freq a) := by
  constructor
  intro z
  rw [freq,Measure.map_apply (D.mr a) (measurableSet_singleton z)]
  refine le_bot_iff.mp ((measure_mono_ae ?_).trans (D.zero z (D.y a-z*D.x a)).le)
  filter_upwards [D.differ a] with b h
  intro hb
  change (D.y b - D.y a) / (D.x b - D.x a) = z at hb
  change D.y b = z * D.x b + (D.y a-z*D.x a)
  rw [div_eq_iff (sub_ne_zero.mpr h)] at hb
  linarith

def level (i : A × ℝ) := Uniform.level (D.freq i.1) i.2
def quant (i : A × A) := D.level (i.1,D.cross i)
def params (i : A × A) := (i.1,D.quant i)
def select (a : A) := Uniform.inverse (D.freq a)

theorem ml : Measurable D.level := by
  let k : (A × ℝ) × A → A × A := fun i => (i.1.1,i.2)
  have mk : Measurable k := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let S := {i : (A × ℝ) × A | D.cross (k i) ≤ i.1.2}
  have ms : MeasurableSet S :=
    measurableSet_le (D.mc.comp mk) (measurable_snd.comp measurable_fst)
  have m := (measurable_const (a := (1:ℝ)) |>.indicator ms).stronglyMeasurable.integral_prod_right'
    (ν := D.ν)
  convert m.measurable using 1
  ext1 i
  change (D.freq i.1).real (Iic i.2) = ∫ j, (D.row i.1 ⁻¹' Iic i.2).indicator 1 j ∂D.ν
  rw [integral_indicator_one ((D.mr i.1) measurableSet_Iic),Measure.real,freq,
    Measure.map_apply (D.mr i.1) measurableSet_Iic]
  rfl

theorem mq : Measurable D.quant := D.ml.comp (measurable_fst.prodMk D.mc)
theorem mpa : Measurable D.params := measurable_fst.prodMk D.mq

theorem push (a : A) :
    D.ν.map (fun j => D.quant (a,j)) = volume.restrict (Ioc (0:ℝ) 1) := by
  have h := Uniform.push (D.freq a)
  exact (Measure.map_map (Uniform.mono (D.freq a)).measurable (D.mr a)).symm.trans h

theorem push_prod : (D.ν.prod D.ν).map D.params = law D.ν := by
  have e : law D.ν = D.ν.prod (volume.restrict (Ioc (0:ℝ) 1)) := by
    have h : {p : A × ℝ | p.2 ∈ Ioc (0:ℝ) 1} = (univ : Set A) ×ˢ Ioc (0:ℝ) 1 := by
      ext; simp
    rw [law,h,← Measure.prod_restrict,Measure.restrict_univ]
  ext S hs
  rw [Measure.map_apply D.mpa hs,Measure.prod_apply (D.mpa hs),e,Measure.prod_apply hs]
  apply lintegral_congr
  intro a
  have m : Measurable (fun j => D.quant (a,j)) := D.mq.comp measurable_prodMk_left
  rw [← D.push a,Measure.map_apply m
    (hs.preimage measurable_prodMk_left)]
  rfl

theorem avoid (a : A) (r : ℝ) : ∀ᵐ j ∂D.ν, D.quant (a,j) ≠ r := by
  have e : Measurable (fun j => D.quant (a,j)) := D.mq.comp measurable_prodMk_left
  simp only [ae_iff,not_not]
  change D.ν ((fun j => D.quant (a,j)) ⁻¹' {r}) = 0
  rw [← Measure.map_apply e (measurableSet_singleton r),D.push]
  exact measure_singleton _

theorem avoid_graph {w : A → ℝ} (mw : Measurable w) :
    ∀ᵐ i ∂D.ν.prod D.ν, D.quant i ≠ w i.1 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun a => D.avoid a (w a))
  exact (measurableSet_eq_fun D.mq (mw.comp measurable_fst)).compl

/-- Only the true incidence parameters require a left inverse.
Avoiding the countably many rational plateau values suffices. -/
theorem recover :
    ∀ᵐ i ∂D.ν.prod D.ν, D.select i.1 (D.quant i) = D.cross i := by
  have bad (q : ℚ) :
      ∀ᵐ i ∂D.ν.prod D.ν, D.quant i ≠ Uniform.level (D.freq i.1) q :=
    D.avoid_graph (w := fun a => D.level (a,q)) (D.ml.comp (measurable_id.prodMk measurable_const))
  filter_upwards [ae_all_iff.mpr bad,D.avoid_graph (w := fun _ => 0) measurable_const,
    D.avoid_graph (w := fun _ => 1) measurable_const] with i nn nz no'
  have e : Uniform.level (D.freq i.1) (D.select i.1 (D.quant i)) = D.quant i :=
    Uniform.right _ ⟨lt_of_le_of_ne measureReal_nonneg nz.symm,
      lt_of_le_of_ne measureReal_le_one no'⟩
  have m := Uniform.mono (D.freq i.1)
  apply le_antisymm
  · by_contra! h
    obtain ⟨q,hq,jq⟩ := exists_rat_btwn h
    exact nn q (le_antisymm (m hq.le) ((m jq.le).trans_eq e))
  · by_contra! h
    obtain ⟨q,hq,jq⟩ := exists_rat_btwn h
    exact nn q (le_antisymm (e.ge.trans (m hq.le)) (m jq.le))

end Cloud
end
end Rect101.Shift.Cut.Sight
