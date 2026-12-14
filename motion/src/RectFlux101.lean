import RectReal101

/-! Integrated divergence on a rectangle and its record truncation.
Only the two diagonal classical partial derivatives of the corrected
field are needed. There is no bound on a boundary trace. -/

namespace Rect101
open Set MeasureTheory
noncomputable section

abbrev Plane := ℝ → ℝ → ℝ
def Reg (f : Plane) := Continuous (Function.uncurry f)
def V (f : Plane) (x y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, f x t
def U (f : Plane) (x y : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t y

variable {a b f g : Plane}

theorem Reg.add (hf : Reg f) (hg : Reg g) : Reg (fun x y => f x y + g x y) :=
  Continuous.add hf hg

theorem Reg.sub (hf : Reg f) (hg : Reg g) : Reg (fun x y => f x y - g x y) :=
  Continuous.sub hf hg

theorem Reg.abs (hf : Reg f) : Reg (fun x y => |f x y|) := Continuous.abs hf

theorem Reg.row (hf : Reg f) (y : ℝ) : Continuous fun x => f x y :=
  Continuous.comp hf (continuous_id.prodMk continuous_const)

theorem Reg.col (hf : Reg f) (x : ℝ) : Continuous (f x) :=
  Continuous.comp (g := Function.uncurry f) (f := fun t => (x,t)) hf (continuous_const.prodMk continuous_id)

theorem Reg.v (hf : Reg f) : Reg (V f) := by
  have h : Continuous (Function.uncurry (fun (p : ℝ × ℝ) t => f p.1 t)) :=
    Continuous.comp hf ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_snd

theorem Reg.u (hf : Reg f) : Reg (U f) := by
  have h : Continuous (Function.uncurry (fun (p : ℝ × ℝ) t => f t p.2)) :=
    Continuous.comp hf (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_fst

theorem Reg.exchange (hf : Reg f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    U (V f) x y = V (U f) x y := by
  have hi : Integrable (Function.uncurry f)
      (((volume : Measure ℝ).restrict (Icc 0 x)).prod (volume.restrict (Icc 0 y))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (Continuous.continuousOn hf)
  simp only [U,V,intervalIntegral.integral_of_le hx,intervalIntegral.integral_of_le hy,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_integral_swap hi

theorem flux {W H : ℝ} (ha : Reg a) (hb : Reg b) (hf : Reg f) (hg : Reg g)
    (da : ∀ s t, Inside W s → Inside H t → HasDerivAt (fun u => a u t) (f s t) s)
    (db : ∀ s t, Inside W s → Inside H t → HasDerivAt (b s) (g s t) t) :
    Balance W H (V a) (U b) (U (V (fun x y => f x y + g x y))) := by
  intro x y hx hy
  have ff (t : ℝ) (ht : t ∈ Set.uIcc 0 y) : U f x t = a x t - a 0 t := by
    rw [uIcc_of_le hy.1] at ht
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((hf.row t).intervalIntegrable 0 x)
    intro s hs
    rw [uIcc_of_le hx.1] at hs
    exact da s t ⟨hs.1,hs.2.trans hx.2⟩ ⟨ht.1,ht.2.trans hy.2⟩
  have gg (s : ℝ) (hs : s ∈ Set.uIcc 0 x) : V g s y = b s y - b s 0 := by
    rw [uIcc_of_le hx.1] at hs
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((hg.col s).intervalIntegrable 0 y)
    intro t ht
    rw [uIcc_of_le hy.1] at ht
    exact db s t ⟨hs.1,hs.2.trans hx.2⟩ ⟨ht.1,ht.2.trans hy.2⟩
  have first : U (V f) x y = V a x y - V a 0 y := by
    rw [hf.exchange hx.1 hy.1]
    simp only [V]
    rw [← intervalIntegral.integral_sub ((ha.col x).intervalIntegrable 0 y)
      ((ha.col 0).intervalIntegrable 0 y)]
    exact intervalIntegral.integral_congr fun t ht => ff t ht
  have second : U (V g) x y = U b x y - U b x 0 := by
    simp only [U]
    rw [← intervalIntegral.integral_sub ((hb.row y).intervalIntegrable 0 x)
      ((hb.row 0).intervalIntegrable 0 x)]
    exact intervalIntegral.integral_congr fun s hs => gg s hs
  rw [← first, ← second]
  simp only [U]
  rw [← intervalIntegral.integral_add ((hf.v.row y).intervalIntegrable 0 x)
    ((hg.v.row y).intervalIntegrable 0 x)]
  exact intervalIntegral.integral_congr fun s _ =>
    (intervalIntegral.integral_add ((hf.col s).intervalIntegrable 0 y)
      ((hg.col s).intervalIntegrable 0 y)).symm

theorem along_integral {L C : ℝ} {a e : ℝ → ℝ} (ha : Continuous a) (he : Continuous e)
    (bound : ∀ t ∈ Icc 0 L, |a t| ≤ C + e t) :
    Along L C (fun t => ∫ s in (0:ℝ)..t, a s) (fun t => ∫ s in (0:ℝ)..t, e s) := by
  intro s t hs hst ht
  have u := (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := a) hst).trans (intervalIntegral.integral_mono_on (g := fun r => C + e r) hst
        (ha.abs.intervalIntegrable _ _) ((continuous_const.add he).intervalIntegrable _ _)
        (fun r hr => bound r ⟨hs.trans hr.1,hr.2.trans ht⟩))
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable s t)
    (he.intervalIntegrable s t), intervalIntegral.integral_const, smul_eq_mul, mul_comm] at u
  unfold Band
  rw [intervalIntegral.integral_interval_sub_left (he.intervalIntegrable _ _)
    (he.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_interval_sub_left (ha.intervalIntegrable 0 t)
    (ha.intervalIntegrable 0 s)] at u
  exact ⟨by linarith [(abs_le.mp u).1],(abs_le.mp u).2⟩

theorem increasing {L : ℝ} {e : ℝ → ℝ} (he : Continuous e)
    (p : ∀ t ∈ Icc 0 L, 0 ≤ e t) :
    MonotoneOn (fun t => ∫ s in (0:ℝ)..t, e s) (Icc 0 L) := by
  intro s hs t ht hst
  apply sub_nonneg.mp
  rw [intervalIntegral.integral_interval_sub_left (he.intervalIntegrable _ _)
    (he.intervalIntegrable _ _)]
  exact intervalIntegral.integral_nonneg hst fun z hz =>
    p z ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩

def bill (m v : Plane) (x y : ℝ) := V (fun s t => |m s t|) x y + v x y

theorem Reg.horizontal {W H C : ℝ} {m v : Plane} (hm : Reg m) (hb : Reg b) (hv : Reg v)
    (bound : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 H, |b x y| ≤ C + v x y)
    (y : ℝ) (hy : Inside H y) :
    Along W C (fun x => U (V m) x y - U b x y) (fun x => U (bill m v) x y) := by
  have q : (fun x => U (V m) x y - U b x y) =
      (fun x => ∫ s in (0:ℝ)..x, (V m s y - b s y)) := by
    funext x
    exact (intervalIntegral.integral_sub ((hm.v.row y).intervalIntegrable 0 x)
      ((hb.row y).intervalIntegrable 0 x)).symm
  rw [q]
  apply along_integral ((hm.v.row y).sub (hb.row y)) ((hm.abs.v.add hv).row y)
  intro s hs
  have e : |V m s y| ≤ V (fun s t => |m s t|) s y :=
    intervalIntegral.abs_integral_le_integral_abs hy.1
  have r := bound s hs y hy
  simp only [Pi.sub_apply]
  linarith [abs_sub (V m s y) (b s y)]

def area (W H : ℝ) (f : Plane) := ∫ z in rect W H, Function.uncurry f z

theorem Reg.v_area {W H : ℝ} (hh : 0 ≤ H) (hf : Reg f) :
    (∫ s in Icc 0 W, V f s H) = area W H f := by
  unfold area rect
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ (ContinuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc) (Continuous.continuousOn hf))]
  simp only [V,intervalIntegral.integral_of_le hh,integral_Icc_eq_integral_Ioc,Function.uncurry_apply_pair]

theorem Reg.u_area {W H : ℝ} (hw : 0 ≤ W) (hf : Reg f) :
    (∫ t in Icc 0 H, U f W t) = area W H f := by
  have hi : Integrable (Function.uncurry f)
      (((volume : Measure ℝ).restrict (Icc 0 W)).prod (volume.restrict (Icc 0 H))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (Continuous.continuousOn hf)
  unfold area rect
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,integral_prod_symm _ hi]
  simp only [U,intervalIntegral.integral_of_le hw,integral_Icc_eq_integral_Ioc,Function.uncurry_apply_pair]

theorem Reg.area_add {W H : ℝ} (hf : Reg f) (hg : Reg g) :
    area W H (fun x y => f x y + g x y) = area W H f + area W H g := by
  exact integral_add (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (Continuous.continuousOn hf)) (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) (Continuous.continuousOn hg))

theorem Reg.bill_area {W H : ℝ} {m v : Plane} (hh : 0 ≤ H) (hm : Reg m) (hv : Reg v) :
    area W H (bill m v) ≤ H * area W H (fun s t => |m s t|) + area W H v := by
  unfold bill
  rw [hm.abs.v.area_add hv, ← hm.abs.v_area hh]
  apply add_le_add_left
  let E : Plane := V (fun s t => |m s t|)
  have hE : Reg E := hm.abs.v
  rw [← hE.v_area hh, ← integral_const_mul]
  have ok : Continuous (fun s => H * E s H) := continuous_const.mul (hE.row H)
  apply setIntegral_mono_on (hE.v.row H).continuousOn.integrableOn_Icc
    ok.continuousOn.integrableOn_Icc measurableSet_Icc
  intro s _
  have mono : MonotoneOn (E s) (Icc 0 H) :=
    increasing (hm.abs.col s) fun _ _ => abs_nonneg _
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := E s)
    (g := fun _ => E s H) hh ((hE.col s).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun t ht =>
      mono ht (right_mem_Icc.mpr hh) ht.2
  simpa only [V, intervalIntegral.integral_const, sub_zero,smul_eq_mul] using h

/-- Given the integrated flux equation, this packages the measurable
Lipschitz truncation and its TWO-dimensional cost. u,v are pointwise
absolute error budgets; m is the divergence of the corrected field. -/
theorem truncate_flux {W H C : ℝ} {m u v : Plane}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (ha : Reg a) (hb : Reg b) (hm : Reg m) (hu : Reg u) (hv : Reg v)
    (bal : Balance W H (V a) (U b) (U (V m)))
    (bound : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 H,
      0 ≤ u x y ∧ 0 ≤ v x y ∧ |a x y| ≤ C + u x y ∧ |b x y| ≤ C + v x y) :
    ∃ (S : Set (ℝ × ℝ)) (B : ℝ × ℝ → ℝ), MeasurableSet S ∧
      S ⊆ rect W H ∧ LipschitzWith ⟨2 * (C+1), by linarith⟩ B ∧
      EqOn B (Function.uncurry (primitive (V a) (U b))) S ∧
      volume.real (rect W H \ S) ≤
        2 * (area W H u + area W H v + H * area W H (fun x y => |m x y|)) := by
  have col (x : ℝ) (hx : Inside W x) : Along H C (V a x) (V u x) :=
    along_integral (ha.col x) (hu.col x) fun y hy => (bound x hx y hy).2.2.1
  have row := hm.horizontal (W := W) (H := H) (C := C) hb hv
    (fun x hx y hy => (bound x hx y hy).2.2.2)
  have mh (y : ℝ) (hy : y ∈ Icc 0 H) :
      MonotoneOn (fun x => U (bill m v) x y) (Icc 0 W) := by
    apply increasing ((hm.abs.v.add hv).row y)
    intro s hs
    exact add_nonneg (intervalIntegral.integral_nonneg hy.1 fun _ _ => abs_nonneg _)
      (bound s hs y hy).2.1
  have mv (x : ℝ) (hx : x ∈ Icc 0 W) : MonotoneOn (V u x) (Icc 0 H) :=
    increasing (hu.col x) fun t ht => (bound x hx t ht).1
  obtain ⟨S,B,hS,sub,lip,eq,cost⟩ := bal.truncate hw hh hc col row
    (hm.abs.v.add hv).u hu.v mh mv
  refine ⟨S,B,hS,sub,lip,eq,cost.trans ?_⟩
  have c : Reg (bill m v) := hm.abs.v.add hv
  have y0 (t : ℝ) : U (bill m v) 0 t = 0 := intervalIntegral.integral_same
  have x0 (s : ℝ) : V u s 0 = 0 := intervalIntegral.integral_same
  simp only [y0,x0,sub_zero,integral_const_mul,c.u_area hw,hu.v_area hh]
  linarith [hm.bill_area (W := W) hh hv]

theorem Reg.deriveV (ha : Reg a) (x y : ℝ) : HasDerivAt (V a x) (a x y) y :=
  intervalIntegral.integral_hasDerivAt_right ((ha.col x).intervalIntegrable _ _)
    ((ha.col x).stronglyMeasurableAtFilter _ _) (ha.col x).continuousAt

theorem Reg.deriveU (hb : Reg b) (x y : ℝ) :
    HasDerivAt (fun s => U b s y) (b x y) x :=
  intervalIntegral.integral_hasDerivAt_right ((hb.row y).intervalIntegrable _ _)
    ((hb.row y).stronglyMeasurableAtFilter _ _) (hb.row y).continuousAt

theorem Balance.derive {W H : ℝ} {m : Plane} (ha : Reg a) (hb : Reg b) (hm : Reg m)
    (bal : Balance W H (V a) (U b) (U (V m))) {x y : ℝ}
    (hx : x ∈ Ioo 0 W) (hy : y ∈ Ioo 0 H) :
    HasDerivAt (fun s => primitive (V a) (U b) s y) (V m x y - b x y) x ∧
    HasDerivAt (primitive (V a) (U b) x) (a x y) y := by
  refine ⟨?_, (ha.deriveV x y).sub_const (U b x 0)⟩
  have d := ((hm.v.deriveU x y).sub (hb.deriveU x y)).const_add (V a 0 y)
  apply d.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with s hs
  have z := bal s y hs ⟨hy.1.le,hy.2.le⟩
  simp only [primitive,Pi.sub_apply]
  linarith

/-- Smooth, corrected field (a,b)=(a₀,b₀)−(ν₁,ν₂), with
f=∂₁a, g=∂₂b. The integral of |f+g| is used, not those of the
individual derivatives. The primitive and all good-set estimates are
outputs, not inputs. -/
theorem smoothTruncate {W H C : ℝ} {n₁ n₂ : Plane}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (ha : Reg a) (hb : Reg b) (hf : Reg f) (hg : Reg g) (h₁ : Reg n₁) (h₂ : Reg n₂)
    (da : ∀ s t, Inside W s → Inside H t → HasDerivAt (fun u => a u t) (f s t) s)
    (db : ∀ s t, Inside W s → Inside H t → HasDerivAt (b s) (g s t) t)
    (bound : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 H,
      |a x y + n₁ x y| ≤ C ∧ |b x y + n₂ x y| ≤ C) :
    ∃ (A : Plane) (S : Set (ℝ × ℝ)) (B : ℝ × ℝ → ℝ),
      Reg A ∧ MeasurableSet S ∧ S ⊆ rect W H ∧
      LipschitzWith ⟨2 * (C+1), by linarith⟩ B ∧ EqOn B (Function.uncurry A) S ∧
      (∀ x ∈ Ioo 0 W, ∀ y ∈ Ioo 0 H,
        HasDerivAt (fun s => A s y) (V (fun s t => f s t + g s t) x y - b x y) x ∧
        HasDerivAt (A x) (a x y) y) ∧
      volume.real (rect W H \ S) ≤
        2 * (area W H (fun x y => |n₁ x y|) + area W H (fun x y => |n₂ x y|) +
          H * area W H (fun x y => |f x y + g x y|)) := by
  have bal := flux ha hb hf hg da db
  have aux (d e : ℝ) (p : |d + e| ≤ C) : |d| ≤ C + |e| := by
    have z := abs_sub (d+e) e
    rw [add_sub_cancel_right] at z
    exact z.trans (add_le_add_left p _)
  obtain ⟨S,B,sm,sub,lip,e,cost⟩ := truncate_flux hw hh hc ha hb (hf.add hg) h₁.abs h₂.abs
    bal (fun x hx y hy => ⟨abs_nonneg _,abs_nonneg _,
      aux _ _ (bound x hx y hy).1,aux _ _ (bound x hx y hy).2⟩)
  have ca : Reg (primitive (V a) (U b)) :=
    Continuous.sub ha.v ((hb.u.row 0).comp continuous_fst)
  exact ⟨_,S,B,ca,sm,sub,lip,e,fun _ hx _ hy =>
    bal.derive ha hb (hf.add hg) hx hy,cost⟩

end
end Rect101
