import RectCloud101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)
open Sweep


def below (p : Pt) := {a | D.y a < p.1 * D.x a + p.2}
def weight (σ : Measure A) (p : Pt) := σ.real (D.below p)
def normal (a : A) : Pt := (D.x a,1)
def rank (p : Pt) : Pt := ∫ a in D.below p, D.normal a ∂D.ν
def jump (i : A × A) := if D.x i.1 < D.x i.2 then D.normal i.2 else -D.normal i.2
def start (a : A) := ∫ j in {j | D.x j < D.x a}, D.normal j ∂D.ν
theorem mbelow (p) : MeasurableSet (D.below p) :=
  measurableSet_lt D.my ((measurable_const.mul D.mx).add measurable_const)
theorem mw (σ : Measure A) [IsFiniteMeasure σ] : Measurable (D.weight σ) :=
  (measurable_measure_prodMk_left
    (s:={p : Pt × A | D.y p.2 < p.1.1 * D.x p.2 + p.1.2})
    (measurableSet_lt (D.my.comp measurable_snd)
      (((measurable_fst.comp measurable_fst).mul (D.mx.comp measurable_snd)).add
        (measurable_snd.comp measurable_fst)))).ennreal_toReal

theorem mn : Measurable D.normal := D.mx.prodMk measurable_const
omit [BorelSpace A] in
theorem bn (a : A) : ‖D.normal a‖ ≤ D.K := by
  simpa only [normal,Prod.norm_def,Real.norm_eq_abs,abs_one] using max_le (D.bound a) D.big
theorem ig : Integrable D.normal D.ν :=
  Integrable.of_bound D.mn.aestronglyMeasurable D.K (ae_of_all _ D.bn)
theorem mf : Measurable D.rank := by
  have h : MeasurableSet {p : Pt × A | D.y p.2 < p.1.1 * D.x p.2 + p.1.2} :=
    measurableSet_lt (D.my.comp measurable_snd)
      (((measurable_fst.comp measurable_fst).mul (D.mx.comp measurable_snd)).add
        (measurable_snd.comp measurable_fst))
  have g := ((D.mn.comp measurable_snd).indicator h).stronglyMeasurable.integral_prod_right'
    (ν := D.ν)
  convert g.measurable using 1
  ext1 p
  rw [rank,←integral_indicator (D.mbelow p)]
  rfl
theorem ms : Measurable D.start := by
  have h := measurableSet_lt (D.mx.comp (measurable_snd (α:=A))) (D.mx.comp measurable_fst)
  have g := ((D.mn.comp measurable_snd).indicator h).stronglyMeasurable.integral_prod_right'
    (ν:=D.ν)
  convert g.measurable using 1
  ext1 a
  rw [start,←integral_indicator (measurableSet_lt D.mx measurable_const)]
  rfl

def sweep : Data A A where
  μ := D.ν
  fin := inferInstance
  T := D.quant
  mt := D.mq
  law := D.push
  u := D.jump
  mu := Measurable.ite (measurableSet_lt (D.mx.comp measurable_fst) (D.mx.comp measurable_snd))
    (D.mn.comp measurable_snd) (D.mn.comp measurable_snd).neg
  b := D.start
  mb := D.ms
  K := D.K
  bd i := by unfold jump; split <;> simpa using D.bn i.2
  pos a := by
    let l : Pt →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ) - D.x a • (ContinuousLinearMap.snd ℝ ℝ ℝ)
    refine ⟨l,?_⟩
    filter_upwards [D.differ a] with b h
    rcases lt_or_gt_of_ne h with t|t
    · simp [jump,t.not_gt,normal,t,sub_eq_add_neg,l]
    · simp [jump,t,normal,l]

theorem on_line (a : A) (s : ℝ) :
    D.rank (move (D.x a) (D.y a) s) = D.sweep.path (a,D.level (a,s)) := by
  let p := move (D.x a) (D.y a) s
  let I := {j | D.x j < D.x a}
  let J := {j | D.quant (a,j) ≤ D.level (a,s)}
  have mi : MeasurableSet I := measurableSet_lt D.mx measurable_const
  have mj : MeasurableSet J := measurableSet_le (D.mq.comp measurable_prodMk_left) measurable_const
  change (∫ j in D.below p,D.normal j ∂D.ν) =
    (∫ j in I,D.normal j ∂D.ν) + ∫ j in J, D.jump (a,j) ∂D.ν
  have ji : Integrable (fun j => D.jump (a,j)) D.ν := D.sweep.int a
  rw [←integral_indicator (D.mbelow p),←integral_indicator mi,←integral_indicator mj,
    ←integral_add (D.ig.indicator mi) (ji.indicator mj)]
  refine integral_congr_ae ?_
  filter_upwards [D.differ a,D.avoid a (D.level (a,s))] with b ne nt
  have m := Uniform.mono (D.freq a)
  have j : b ∈ J ↔ D.row a b < s := by
    change D.quant (a,b) ≤ D.level (a,s) ↔ _
    constructor
    · intro e
      exact lt_of_not_ge (fun h => nt (le_antisymm e (m h)))
    · exact fun h => m h.le
  have z : D.row a b ≠ s := fun e => nt (congrArg (Uniform.level (D.freq a)) e)
  change (D.below p).indicator D.normal b =
    I.indicator D.normal b + J.indicator (fun j => D.jump (a,j)) b
  rcases lt_or_gt_of_ne ne with h | h
  · have y : b ∈ D.below p ↔ s < D.row a b := by
      change D.y b < s*D.x b+(D.y a-s*D.x a) ↔ s < (D.y b-D.y a)/(D.x b-D.x a)
      rw [lt_div_iff_of_neg (sub_neg.mpr h)]
      constructor <;> intro e <;> linarith
    rcases lt_or_gt_of_ne z with e|e
    · rw [indicator_of_notMem (mt y.mp e.not_gt),indicator_of_mem (show b ∈ I from h),
        indicator_of_mem (j.mpr e)]
      simp [jump,h.not_gt]
    · rw [indicator_of_mem (y.mpr e),indicator_of_mem (show b ∈ I from h),
        indicator_of_notMem (mt j.mp e.not_gt),add_zero]
  · have y : b ∈ D.below p ↔ D.row a b < s := by
      change D.y b < s*D.x b+(D.y a-s*D.x a) ↔ (D.y b-D.y a)/(D.x b-D.x a) < s
      rw [div_lt_iff₀ (sub_pos.mpr h)]
      constructor <;> intro e <;> linarith
    rw [indicator_of_notMem (show b ∉ I from h.not_gt), zero_add]
    rcases lt_or_gt_of_ne z with e|e
    · rw [indicator_of_mem (y.mpr e),indicator_of_mem (j.mpr e)]
      simp [jump,h]
    · rw [indicator_of_notMem (mt y.mp e.not_gt),indicator_of_notMem (mt j.mp e.not_gt)]

theorem rank_params (i : A × A) : D.rank (D.point i) = D.sweep.path (D.params i) :=
  D.on_line i.1 (D.cross i)
theorem line (a : A) : MonotoneOn (D.select a) (Ioo (0:ℝ) 1) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, D.rank (move (D.x a) (D.y a) (D.select a t)) = D.sweep.path (a,t) := by
  refine ⟨Uniform.ordered _,fun t ht => ?_⟩
  rw [D.on_line,show D.level (a,D.select a t) = t from Uniform.right _ ht]

theorem produce (η : Measure (A × A)) (K : ℝ) (hk : D.K ≤ K)
    (pairs : η ≤ ENNReal.ofReal K • D.ν.prod D.ν)
    (area : η.map (D.rank ∘ D.point) ≤ ENNReal.ofReal K • volume) :
    ∃ L : Pool A D.rank, L.ν = D.ν ∧ L.μ = η.map D.params ∧ L.K = K ∧ L.Γ = D.sweep.path ∧
      L.x = D.x ∧ L.y = D.y ∧ L.s = D.select ∧
      (∀ᵐ i ∂L.μ,L.vel i ≠ 0) ∧ L.μ.map L.Γ = η.map (D.rank ∘ D.point) := by
  have dom : η.map D.params ≤ ENNReal.ofReal K • law D.ν := by
    rw [←D.push_prod,←Measure.map_smul]
    exact Measure.map_mono pairs D.mpa
  have e : (η.map D.params).map D.sweep.path = η.map (D.rank ∘ D.point) := by
    rw [Measure.map_map D.sweep.meas D.mpa]
    exact Measure.map_congr (ae_of_all _ fun i => (D.rank_params i).symm)
  obtain ⟨L,l,m,k,g,x,y,s,n⟩ :=
    D.sweep.build D.ν _ _ _ _ _ _ hk dom (e.le.trans area) (ae_of_all _ fun i => D.line i.1)
  exact ⟨L,l,m,k,g,x,y,s,n,by rwa [m,g]⟩

end
end Rect101.Shift.Cut.Sight.Cloud
