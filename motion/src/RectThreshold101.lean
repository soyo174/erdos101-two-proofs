import RectCharge101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

open Sweep
variable {σ : Measure A} [IsProbabilityMeasure σ]

/-- Retain all coordinates but change the population used for the clock. -/
def rebase (ac : σ ≪ D.ν) : Cloud A :=
  ⟨σ,inferInstance,D.x,D.y,D.my,fun x => ac (D.vert x),fun s t => ac (D.zero s t),D.K,D.big,D.bound⟩

def cut (i : A × ℝ) : ℝ :=
  if i.2 ∈ Ioo (0:ℝ) 1 then sInf {s | D.level (i.1,s) = i.2} else 0

theorem minimal (a : A) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    D.level (a,D.cut (a,t)) = t ∧ ∀ s : ℝ, D.cut (a,t) ≤ s ↔ t ≤ D.level (a,s) := by
  let S := {s | D.level (a,s) = t}
  have hn : S.Nonempty := Uniform.onto (D.freq a) ht
  obtain ⟨r,hr,rt⟩ := exists_between ht.1
  obtain ⟨y,hy⟩ := Uniform.onto (D.freq a) (show r ∈ Ioo (0:ℝ) 1 from ⟨hr,rt.trans ht.2⟩)
  have m : Monotone (fun s => D.level (a,s)) := Uniform.mono (D.freq a)
  have hb : BddBelow S := by
    refine ⟨y,?_⟩
    intro s hs
    change D.level (a,s) = t at hs
    exact le_of_not_gt fun v => rt.not_ge (hs.ge.trans ((m v.le).trans_eq hy))
  have hc : IsClosed S := isClosed_eq (Uniform.cont (D.freq a)) continuous_const
  have e : D.cut (a,t) = sInf S := if_pos ht
  rw [e]
  have f : D.level (a,sInf S) = t := hc.csInf_mem hn hb
  refine ⟨f, fun s => ⟨fun g => f.ge.trans (m g),fun g => ?_⟩⟩
  exact le_of_not_gt fun n => n.not_ge
    (csInf_le hb (show s ∈ S from le_antisymm ((m n.le).trans_eq f) g))

theorem cut_meas : Measurable D.cut := by
  apply measurable_of_Iic
  intro x
  let H := {i : A × ℝ | i.2 ∈ Ioo (0:ℝ) 1}
  let J := {i : A × ℝ | i.2 ≤ D.level (i.1,x)}
  have h : MeasurableSet H := measurable_snd measurableSet_Ioo
  have j : MeasurableSet J := measurableSet_le measurable_snd (D.ml.comp
    (measurable_fst.prodMk measurable_const))
  have e : D.cut ⁻¹' Iic x = (H ∩ J) ∪ (Hᶜ ∩ {i | (0:ℝ) ≤ x}) := by
    ext i
    by_cases t : i.2 ∈ Ioo (0:ℝ) 1
    · have a : i ∈ H := t
      simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,a,mem_compl_iff,not_true_eq_false,
        false_and,true_and,or_false]
      exact (D.minimal i.1 t).2 x
    · have a : i ∉ H := t
      simp only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,a,mem_compl_iff,not_false_eq_true,
        false_and,true_and,false_or,cut,if_neg t,mem_ofPred_eq]
  rw [e]
  exact (h.inter j).union (h.compl.inter (MeasurableSet.const _))

def spot (i : A × ℝ) := move (D.x i.1) (D.y i.1) (D.cut i)

theorem spot_meas : Measurable D.spot :=
  D.cut_meas.prodMk ((D.my.comp measurable_fst).sub (D.cut_meas.mul (D.mx.comp measurable_fst)))

theorem spot_push (τ : Measure A) [IsFiniteMeasure τ] :
    (τ.prod (volume.restrict (Ioo (0:ℝ) 1))).map D.spot = (τ.prod D.ν).map D.point := by
  have mp : (τ.prod D.ν).map D.params = τ.prod (volume.restrict (Ioo (0:ℝ) 1)) := by
    ext S hs
    rw [Measure.map_apply D.mpa hs,Measure.prod_apply (D.mpa hs),Measure.prod_apply hs]
    apply lintegral_congr
    intro a
    have m : Measurable (fun j => D.quant (a,j)) := D.mq.comp measurable_prodMk_left
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← D.push a,
      Measure.map_apply m (hs.preimage measurable_prodMk_left)]
    rfl
  rw [← mp,Measure.map_map D.spot_meas D.mpa]
  apply Measure.map_congr
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (D.spot_meas.comp D.mpa) D.mp)).mpr
  refine Eventually.of_forall fun b => ?_
  filter_upwards [D.avoid b 0,D.avoid b 1,
    ae_all_iff.mpr (fun q : ℚ => D.avoid b (D.level (b,q)))]
    with a nz no' nn
  have ht : D.quant (b,a) ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne measureReal_nonneg nz.symm,lt_of_le_of_ne measureReal_le_one no'⟩
  obtain ⟨e,h⟩ := D.minimal b ht
  have r := (h (D.cross (b,a))).mpr le_rfl
  have f := le_antisymm r (show D.cross (b,a) ≤ D.cut (b,D.quant (b,a)) by
    by_contra! l
    obtain ⟨q,hq,jq⟩ := exists_rat_btwn l
    have m : Monotone (fun s => D.level (b,s)) := Uniform.mono (D.freq b)
    exact nn q (le_antisymm (e.ge.trans (m hq.le)) (m jq.le)))
  exact congrArg (move (D.x b) (D.y b)) f

theorem clock {b : A} (hi : ∀ᵐ a ∂D.ν, D.x a < D.x b) (s : ℝ) :
    D.level (b,s) = 1 - D.weight D.ν (move (D.x b) (D.y b) s) := by
  have e : D.row b ⁻¹' Iic s =ᵐ[D.ν] (D.below (move (D.x b) (D.y b) s))ᶜ := by
    filter_upwards [hi] with a ha
    apply propext
    change (D.y a - D.y b) / (D.x a - D.x b) ≤ s ↔ ¬ D.y a < s*D.x a + (D.y b-s*D.x b)
    rw [div_le_iff_of_neg (sub_neg.mpr ha)]
    constructor <;> intro w <;> linarith
  change (D.freq b).real (Iic s) = _
  rw [freq,Measure.real,Measure.map_apply (D.mr b) measurableSet_Iic,← Measure.real_def,
    measureReal_congr e]
  change D.ν.real ((D.below (move (D.x b) (D.y b) s))ᶜ : Set A) = _
  rw [measureReal_compl (D.mbelow _)]
  simp [weight]

/-- The lower quantile sheet cannot decrease faster than the separator
slope: a strictly earlier time on the second high-x leaf would already
give at least the target level. -/
theorem order {m δ t : ℝ} (dp : 0<δ) (ht : t ∈ Ioo (0:ℝ) 1)
    (low : ∀ᵐ a ∂D.ν, D.x a ≤ m-δ) {b c : A}
    (hb : m+δ ≤ D.x b) (hc : m+δ ≤ D.x c)
    (l : D.cut (b,t) ≤ D.cut (c,t)) :
    0 ≤ (D.cut (c,t)-D.cut (b,t))*m + ((D.spot (c,t)).2-(D.spot (b,t)).2) := by
  let p := D.cut (b,t)
  let q := D.cut (c,t)
  by_contra! ng
  change (q-p)*m + (D.y c-q*D.x c - (D.y b-p*D.x b)) < 0 at ng
  have e : ∃ w : ℝ, w < q ∧ (q-p)*m +
      (D.y c-q*D.x c - (D.y b-p*D.x b)) + (q-w)*(2*D.K) < 0 := by
    let f := fun w : ℝ => (q-p)*m +
      (D.y c-q*D.x c - (D.y b-p*D.x b)) + (q-w)*(2*D.K)
    have f0 : f q < 0 := by simpa [f] using ng
    have fe : Continuous f := by unfold f; fun_prop
    have a : ∀ᶠ w in 𝓝[<] q, f w < 0 :=
      ((fe.continuousAt.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds f0))
    have d : ∀ᶠ w in 𝓝[<] q, w < q := self_mem_nhdsWithin
    exact (d.and a).exists
  obtain ⟨w,hw,n⟩ := e
  have sub : D.row b ⁻¹' Iic p ≤ᵐ[D.ν] D.row c ⁻¹' Iic w := by
    filter_upwards [low] with a ha
    intro h
    change (D.y a-D.y b)/(D.x a-D.x b) ≤ p at h
    change (D.y a-D.y c)/(D.x a-D.x c) ≤ w
    rw [div_le_iff_of_neg (by linarith : D.x a - D.x b < 0)] at h
    rw [div_le_iff_of_neg (by linarith : D.x a - D.x c < 0)]
    have h₁ := mul_le_mul_of_nonneg_left (show D.x a ≤ m by linarith) (sub_nonneg.mpr l)
    have h₂ := mul_le_mul_of_nonneg_left
      (show D.x c - D.x a ≤ 2*D.K by
        linarith [(abs_le.mp (D.bound c)).2,(abs_le.mp (D.bound a)).1]) (sub_nonneg.mpr hw.le)
    change (q-p)*D.x a ≤ (q-p)*m at h₁
    linarith
  have h : D.level (b,p) ≤ D.level (c,w) := by
    unfold level Uniform.level freq Measure.real
    simp only [Measure.map_apply (D.mr _) measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  exact hw.not_ge (((D.minimal c ht).2 w).mpr ((D.minimal b ht).1.ge.trans h))

end
end Rect101.Shift.Cut.Sight.Cloud
