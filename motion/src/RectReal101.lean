import RectRecords101
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Specialization to a real rectangle. -/
namespace Rect101
open Set

theorem dist_real (x y : ℝ) : dist x y = |x - y| := by
  unfold dist
  split
  · next h => rw [abs_of_nonpos (by linarith)]; ring
  · next h => rw [abs_of_nonneg (by linarith)]

theorem peak_exists {L : ℝ} {E : ℝ → ℝ}
    (he : ContinuousOn E (Icc 0 L)) (hm : MonotoneOn E (Icc 0 L)) :
    ∃ m, Peak L E m := by
  classical
  have hx (t : ℝ) : ∃ z : ℝ, Inside L t →
      z ∈ Icc 0 t ∧ IsMaxOn (fun u : ℝ => u - E u) (Icc 0 t) z := by
    by_cases h : Inside L t
    · have sub : Icc 0 t ⊆ Icc 0 L :=
        fun _ hu => ⟨hu.1, hu.2.trans h.2⟩
      obtain ⟨z,hz,hd⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr h.1) ((continuousOn_id.sub he).mono sub)
      exact ⟨z, fun _ => ⟨hz,hd⟩⟩
    · exact ⟨0, fun hs => (h hs).elim⟩
  choose z hz using hx
  refine ⟨fun t => z t - E (z t), ?_, ?_, ?_⟩
  · intro s t hs hst ht
    exact hm ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
  · intro s t hs hst ht
    exact (hz t ⟨hs.trans hst,ht⟩).2 ⟨hs,hst⟩
  · intro t ht
    exact ⟨z t,(hz t ht).1.1,(hz t ht).1.2,rfl⟩

/-- The output exists on the whole plane, with no positive-measure
assumption on the good set and no bound on a boundary trace. -/
theorem real_extension {W H C : ℝ} {A X Y : ℝ → ℝ → ℝ}
    (hc : 0 ≤ C) (a : Axes W H C A X Y) :
    ∃ B : ℝ × ℝ → ℝ, LipschitzWith ⟨2 * (C+1), by linarith⟩ B ∧
      ∀ x y, Good W H X Y x y → B (x,y) = A x y := by
  have h : LipschitzOnWith ⟨2 * (C+1), by linarith⟩
      (fun p : ℝ × ℝ => A p.1 p.2) {p | Good W H X Y p.1 p.2} := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro p hp q hq
    have u := a.lipschitz (x := p.1) (y := p.2) (u := q.1) (v := q.2) hp hq
    rw [dist_real,dist_real] at u
    rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    change |A p.1 p.2 - A q.1 q.2| ≤ (2*(C+1))*max |p.1-q.1| |p.2-q.2|
    have ub : |A p.1 p.2 - A q.1 q.2| ≤
        (C+1) * (|p.1 - q.1| + |p.2 - q.2|) :=
      abs_le.mpr ⟨by linarith [u.2],u.1⟩
    refine ub.trans ?_
    have c : 0 ≤ C+1 := by linarith
    have r := mul_le_mul_of_nonneg_left
        (le_max_left |p.1-q.1| |p.2-q.2|) c
    have s := mul_le_mul_of_nonneg_left
        (le_max_right |p.1-q.1| |p.2-q.2|) c
    linarith
  obtain ⟨B,b,hB⟩ := h.extend_real
  exact ⟨B,b,fun x y e => (hB (x := (x,y)) e).symm⟩

open MeasureTheory

theorem Peak.lip {L : ℝ} {E m : ℝ → ℝ} (h : Peak L E m) :
    LipschitzOnWith 1 m (Icc 0 L) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨a,b⟩ := h.inc hx.1 hxy hy.2
    rw [abs_of_nonpos (by linarith : m x - m y ≤ 0), abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨a,b⟩ := h.inc hy.1 hyx hx.2
    rw [abs_of_nonneg (by linarith : 0 ≤ m x - m y), abs_of_nonneg (by linarith)]
    linarith

theorem no_growth {f : ℝ → ℝ} {S : Set ℝ} (hf : LipschitzOnWith 1 f S) :
    volume (f '' S) ≤ volume S := by
  have h := hf.hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa only [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.rpow_one,one_mul] using h

theorem left_bad {L : ℝ} {E : ℝ → ℝ} (hL : 0 ≤ L)
    (he : ContinuousOn E (Icc 0 L)) (hm : MonotoneOn E (Icc 0 L)) :
    volume.real {x ∈ Icc 0 L | ¬Left E x} ≤ E L - E 0 := by
  obtain ⟨m,h⟩ := peak_exists he hm
  let G := {x ∈ Icc (0:ℝ) L | m x = x - E x}
  have sub : G ⊆ Icc 0 L := fun _ hz => hz.1
  have mc := h.lip.continuousOn
  have mg : MeasurableSet G := by
    have hc : IsClosed G := isClosed_Icc.isClosed_eq mc (continuousOn_id.sub he)
    exact hc.measurableSet
  have inc : Icc (m 0) (m L) ⊆ m '' G := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hL mc hz
    obtain ⟨s,hs,hs',r⟩ := h.witness t ht
    have a := (h.inc hs hs' ht.2).1
    have b := h.upper s s hs (le_refl _) (hs'.trans ht.2)
    exact ⟨s, ⟨⟨hs,hs'.trans ht.2⟩, by linarith⟩, by linarith⟩
  have hg : volume (Icc (m 0) (m L)) ≤ volume G :=
    (measure_mono inc).trans (no_growth (h.lip.mono sub))
  have gg : volume G ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono sub)
  have m' : volume.real (Icc (m 0) (m L)) ≤ volume.real G :=
    ENNReal.toReal_mono gg hg
  have bad : {x ∈ Icc 0 L | ¬Left E x} ⊆ Icc 0 L \ G := by
    intro x hx
    refine ⟨hx.1, fun g => hx.2 ?_⟩
    intro s hs hs'
    exact (h.upper s x hs hs' hx.1.2).trans_eq g.2
  refine (measureReal_mono bad (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono sdiff_subset))).trans ?_
  rw [measureReal_sdiff sub mg (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top), Real.volume_real_Icc, sub_zero, max_eq_left hL]
  have u := h.upper L L hL (le_refl _) (le_refl _)
  obtain ⟨s,hs,hs',e⟩ := h.witness 0 ⟨le_refl _,hL⟩
  rw [le_antisymm hs' hs] at e
  rw [Real.volume_real_Icc] at m'
  linarith [le_max_left (m L - m 0) 0]

theorem record_bad {L : ℝ} {E : ℝ → ℝ} (hL : 0 ≤ L)
    (he : ContinuousOn E (Icc 0 L)) (hm : MonotoneOn E (Icc 0 L)) :
    volume.real {x ∈ Icc 0 L | ¬Record L E x} ≤ 2 * (E L - E 0) := by
  let T := fun t : ℝ => L-t
  have inside : MapsTo T (Icc 0 L) (Icc 0 L) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have c : ContinuousOn (Flip L E) (Icc 0 L) :=
    continuousOn_const.sub (he.comp (continuousOn_const.sub continuousOn_id) inside)
  have m : MonotoneOn (Flip L E) (Icc 0 L) := by
    intro x hx y hy hxy
    exact sub_le_sub_left (hm (inside hy) (inside hx) (sub_le_sub_left hxy _)) _
  let S := {x ∈ Icc 0 L | ¬Left (Flip L E) x}
  let R := {x ∈ Icc 0 L | ¬Left E x}
  have le : {x ∈ Icc 0 L | ¬Record L E x} ⊆ R ∪ T '' S := by
    intro x hx
    by_cases yes : Left E x
    · refine Or.inr ⟨T x, ⟨inside hx.1, fun h => hx.2 ⟨yes, flip_record.mp h⟩⟩, ?_⟩
      exact sub_sub_cancel L x
    exact Or.inl ⟨hx.1,yes⟩
  have fin : volume (Icc (0:ℝ) L) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have q : R ∪ T '' S ⊆ Icc 0 L := by
    rintro z (hz | ⟨x,hx,rfl⟩)
    · exact hz.1
    · exact inside hx.1
  have f : LipschitzOnWith 1 T S := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s _ t _
    simp only [T,Real.dist_eq,NNReal.coe_one,one_mul]
    rw [show L - s - (L - t) = -(s-t) by ring,abs_neg]
  have h' : volume.real (T '' S) ≤ volume.real S :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top fin (measure_mono fun _ h => h.1)) (no_growth f)
  have l : volume.real R ≤ E L - E 0 := left_bad hL he hm
  have r : volume.real S ≤ E L - E 0 := by
    have b := left_bad hL c m
    simpa only [Flip, sub_self, sub_zero] using b
  refine (measureReal_mono le (ne_top_of_le_ne_top fin (measure_mono q))).trans ?_
  exact (measureReal_union_le R (T '' S)).trans (by linarith)

noncomputable section

theorem continuous_record {L : ℝ} {p : ℝ × ℝ → ℝ} {E : ℝ × ℝ → ℝ → ℝ}
    (hp : Continuous p) (hc : Continuous fun z => E z (p z))
    (he : ∀ t, Continuous fun z => E z t) :
    IsClosed {z | Record L (E z) (p z)} := by
  have U : {z | Record L (E z) (p z)} =
      (⋂ t : ℝ, ⋂ (_ : 0 ≤ t), ({z | p z ≤ t} ∪
        {z | t - E z t ≤ p z - E z (p z)})) ∩
      (⋂ t : ℝ, ⋂ (_ : t ≤ L), ({z | t ≤ p z} ∪
        {z | p z - E z (p z) ≤ t - E z t})) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    constructor
    · intro h
      constructor
      · intro t ht
        rcases le_total (p z) t with a | a
        · exact Or.inl a
        · exact Or.inr (h.1 t ht a)
      · intro t ht
        rcases le_total t (p z) with a | a
        · exact Or.inl a
        · exact Or.inr (h.2 t a ht)
    · intro h
      constructor
      · intro t ht h'
        rcases h.1 t ht with a | a
        · rw [le_antisymm h' a]
        · exact a
      · intro t ht h'
        rcases h.2 t h' with a | a
        · rw [le_antisymm a ht]
        · exact a
  rw [U]
  exact IsClosed.inter
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      (isClosed_le hp continuous_const).union
        (isClosed_le (continuous_const.sub (he t)) (hp.sub hc)))
    (isClosed_iInter fun t => isClosed_iInter fun _ =>
      (isClosed_le continuous_const hp).union
        (isClosed_le (hp.sub hc) (continuous_const.sub (he t))))

def rect (W H : ℝ) : Set (ℝ × ℝ) := Icc 0 W ×ˢ Icc 0 H

def rowBad (W : ℝ) (X : ℝ → ℝ → ℝ) :=
  {z : ℝ × ℝ | ¬Record W (fun t => X t z.2) z.1}

def colBad (H : ℝ) (Y : ℝ → ℝ → ℝ) :=
  {z : ℝ × ℝ | ¬Record H (Y z.1) z.2}

theorem row_meas {W : ℝ} {X : ℝ → ℝ → ℝ} (hx : Continuous (Function.uncurry X)) :
    MeasurableSet (rowBad W X) := by
  have h := continuous_record (L := W) (p := Prod.fst) (E := fun z t => X t z.2)
    continuous_fst hx (fun _ => hx.comp (continuous_const.prodMk continuous_snd))
  exact h.isOpen_compl.measurableSet

theorem col_meas {H : ℝ} {Y : ℝ → ℝ → ℝ} (hy : Continuous (Function.uncurry Y)) :
    MeasurableSet (colBad H Y) := by
  have h := continuous_record (L := H) (p := Prod.snd) (E := fun z => Y z.1)
    continuous_snd hy (fun _ => hy.comp (continuous_fst.prodMk continuous_const))
  exact h.isOpen_compl.measurableSet

theorem rect_fubini {W H : ℝ} {S : Set (ℝ × ℝ)} (h : MeasurableSet S) :
    volume.real (S ∩ rect W H) =
      ∫ x in Icc 0 W, volume.real ((fun y => (x,y)) ⁻¹' S ∩ Icc 0 H) := by
  let f : ℝ × ℝ → ℝ := S.indicator 1
  let μ := (volume : Measure ℝ).restrict (Icc 0 W)
  let ν := (volume : Measure ℝ).restrict (Icc 0 H)
  have ok : Integrable f (μ.prod ν) := (integrable_const (1:ℝ)).indicator h
  have e (x : ℝ) : (∫ y, f (x,y) ∂ν) =
      volume.real ((fun y => (x,y)) ⁻¹' S ∩ Icc 0 H) := by
    have hm : MeasurableSet ((fun y => (x,y)) ⁻¹' S) := h.preimage (measurable_const.prodMk measurable_id :
      Measurable fun y : ℝ => (x,y))
    rw [← measureReal_restrict_apply hm, ← integral_indicator_one hm]
    rfl
  have d := integral_prod f ok
  simp_rw [e] at d
  rw [← d]
  dsimp only [μ,ν,f]
  rw [integral_indicator_one h, Measure.prod_restrict,
    measureReal_restrict_apply h,Measure.volume_eq_prod ℝ ℝ]
  rfl

theorem rect_fubini' {W H : ℝ} {S : Set (ℝ × ℝ)} (h : MeasurableSet S) :
    volume.real (S ∩ rect W H) =
      ∫ y in Icc 0 H, volume.real ((fun x => (x,y)) ⁻¹' S ∩ Icc 0 W) := by
  let f : ℝ × ℝ → ℝ := S.indicator 1
  let μ := (volume : Measure ℝ).restrict (Icc 0 W)
  let ν := (volume : Measure ℝ).restrict (Icc 0 H)
  have ok : Integrable f (μ.prod ν) := (integrable_const (1:ℝ)).indicator h
  have e (y : ℝ) : (∫ x, f (x,y) ∂μ) =
      volume.real ((fun x => (x,y)) ⁻¹' S ∩ Icc 0 W) := by
    have hm : MeasurableSet ((fun x => (x,y)) ⁻¹' S) := h.preimage (measurable_id.prodMk measurable_const :
      Measurable fun x : ℝ => (x,y))
    rw [← measureReal_restrict_apply hm, ← integral_indicator_one hm]
    rfl
  have d := integral_prod_symm f ok
  simp_rw [e] at d
  rw [← d]
  dsimp only [μ,ν,f]
  rw [integral_indicator_one h, Measure.prod_restrict,
    measureReal_restrict_apply h,Measure.volume_eq_prod ℝ ℝ]
  rfl

def clean (W H : ℝ) (X Y : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | Good W H X Y p.1 p.2}

theorem clean_meas {W H : ℝ} {X Y : ℝ → ℝ → ℝ} (hx : Continuous (Function.uncurry X))
    (hy : Continuous (Function.uncurry Y)) : MeasurableSet (clean W H X Y) := by
  have eq : clean W H X Y = rect W H \ (rowBad W X ∪ colBad H Y) := by
    ext ⟨x,y⟩
    simp only [clean, Good, rect, rowBad,colBad, Inside, mem_sdiff, mem_union,
      mem_prod,mem_Icc, mem_ofPred_eq]
    tauto
  rw [eq]
  exact (measurableSet_Icc.prod measurableSet_Icc).diff ((row_meas hx).union (col_meas hy))

/-- Full exceptional-area estimate, via genuine Lebesgue measure. -/
theorem bad_area {W H : ℝ} {X Y : ℝ → ℝ → ℝ} (hw : 0 ≤ W) (hh : 0 ≤ H)
    (hx : Continuous (Function.uncurry X)) (hy : Continuous (Function.uncurry Y))
    (mx : ∀ y ∈ Icc 0 H, MonotoneOn (fun x => X x y) (Icc 0 W))
    (my : ∀ x ∈ Icc 0 W, MonotoneOn (Y x) (Icc 0 H)) :
    volume.real (rect W H \ clean W H X Y) ≤
      (∫ y in Icc 0 H, 2 * (X W y - X 0 y)) +
      (∫ x in Icc 0 W, 2 * (Y x H - Y x 0)) := by
  have eq : rect W H \ clean W H X Y =
      rowBad W X ∩ rect W H ∪ colBad H Y ∩ rect W H := by
    ext ⟨x,y⟩
    simp only [rect, clean, Good, rowBad,colBad, Inside, mem_sdiff, mem_union,
      mem_prod,mem_Icc,mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [eq]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [rect_fubini' (row_meas hx)]
    have cx (x : ℝ) : Continuous (X x) :=
      hx.comp (continuous_const.prodMk continuous_id)
    have ci : Continuous (fun y => 2 * (X W y - X 0 y)) :=
      continuous_const.mul ((cx W).sub (cx 0))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      ci.continuousOn.integrableOn_Icc ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y h
    have cy : Continuous (fun x => X x y) := hx.comp (continuous_id.prodMk continuous_const)
    rw [inter_comm]
    exact record_bad hw cy.continuousOn (mx y h)
  · rw [rect_fubini (col_meas hy)]
    have cy (y : ℝ) : Continuous (fun x => Y x y) :=
      hy.comp (continuous_id.prodMk continuous_const)
    have ci : Continuous (fun x => 2 * (Y x H - Y x 0)) :=
      continuous_const.mul ((cy H).sub (cy 0))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      ci.continuousOn.integrableOn_Icc ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x h
    have cx : Continuous (Y x) := hy.comp (continuous_const.prodMk continuous_id)
    rw [inter_comm]
    exact record_bad hh cx.continuousOn (my x h)

/-- End-to-end truncation, once the two integrated flux identities and
bounds on coordinate increments are known. -/
theorem Balance.truncate {W H C : ℝ} {D R M X Y : ℝ → ℝ → ℝ}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (b : Balance W H D R M)
    (v : ∀ x, Inside W x → Along H C (D x) (Y x))
    (h : ∀ y, Inside H y →
      Along W C (fun x => M x y - R x y) (fun x => X x y))
    (hx : Continuous (Function.uncurry X)) (hy : Continuous (Function.uncurry Y))
    (mx : ∀ y ∈ Icc 0 H, MonotoneOn (fun x => X x y) (Icc 0 W))
    (my : ∀ x ∈ Icc 0 W, MonotoneOn (Y x) (Icc 0 H)) :
    ∃ (S : Set (ℝ × ℝ)) (B : ℝ × ℝ → ℝ), MeasurableSet S ∧
      S ⊆ rect W H ∧ LipschitzWith ⟨2 * (C+1), by linarith⟩ B ∧
      EqOn B (Function.uncurry (primitive D R)) S ∧
      volume.real (rect W H \ S) ≤
        (∫ y in Icc 0 H, 2 * (X W y - X 0 y)) +
        (∫ x in Icc 0 W, 2 * (Y x H - Y x 0)) := by
  obtain ⟨B,lip,e⟩ := real_extension hc (b.axes v h)
  refine ⟨clean W H X Y,B,clean_meas hx hy,?_,lip,?_,bad_area hw hh hx hy mx my⟩
  · intro p hp
    exact ⟨hp.1,hp.2.1⟩
  · exact fun p hp => e p.1 p.2 hp

end
end Rect101
