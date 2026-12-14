import RectPacked101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

def test (x : ℝ) (q : Pt) := q.1*x+q.2
def wedge (p q : Pt) := p.1*q.2-p.2*q.1
abbrev Trace (Φ : Pt → Pt) (w : Pt) (L : Filter ℝ) (p : ℝ → Pt) (a : Pt) :=
  Tendsto (fun r => r⁻¹ • (Φ (p r)-w)) L (𝓝 a)
def Compares (Φ : Pt → Pt) (w : Pt) (x : ℝ) (v : Pt) :=
  ∀ {L : Filter ℝ} [L.NeBot] {p q : ℝ → Pt} {a b : Pt}, L ≤ 𝓝[>] 0 →
    Trace Φ w L p a → Trace Φ w L q b → wedge v a < wedge v b →
    ∃ f : ℝ → ℝ, Tendsto f L (𝓝 x) ∧ ∀ᶠ r in L, 0 ≤ test (f r) (q r-p r)

theorem monotone_rank (p q : Pt) :
    0 ≤ (q.1-p.1)*(D.rank q-D.rank p).1 + (q.2-p.2)*(D.rank q-D.rank p).2 := by
  let d := q.1-p.1
  let e := q.2-p.2
  let f : Pt →L[ℝ] ℝ := d • ContinuousLinearMap.fst ℝ ℝ ℝ +
    e • ContinuousLinearMap.snd ℝ ℝ ℝ
  let v := fun a => (D.below q).indicator D.normal a - (D.below p).indicator D.normal a
  let b := fun a => (D.below q).indicator (1 : A → ℝ) a - (D.below p).indicator 1 a
  have iv : Integrable v D.ν := (D.ig.indicator (D.mbelow q)).sub (D.ig.indicator (D.mbelow p))
  have eq (a : A) : f (v a) = |b a| * |d*D.x a+e| := by
    have fn : f (D.normal a) = d*D.x a+e := by simp [f,normal]
    simp only [v,b,map_sub]
    by_cases u : a ∈ D.below q <;> by_cases t : a ∈ D.below p <;>
      simp [Set.indicator,u,t,fn]
    · change D.y a < q.1*D.x a+q.2 at u
      change ¬D.y a < p.1*D.x a+p.2 at t
      exact (abs_of_nonneg (show 0≤d*D.x a+e by unfold d e; linarith)).symm
    change D.y a < p.1*D.x a+p.2 at t
    change ¬D.y a < q.1*D.x a+q.2 at u
    simpa using (abs_of_nonpos (show d*D.x a+e≤0 by unfold d e; linarith)).symm
  have veq : ∫ a, v a ∂D.ν = D.rank q-D.rank p := by
    unfold v rank
    rw [integral_sub (D.ig.indicator (D.mbelow q)) (D.ig.indicator (D.mbelow p)),
      integral_indicator (D.mbelow q),integral_indicator (D.mbelow p)]
  change 0 ≤ f (D.rank q-D.rank p)
  rw [←veq,←f.integral_comp_comm iv]
  exact integral_nonneg fun a => by rw [eq]; positivity

private theorem at_touch (p q : Pt) (x : ℝ) (u : Pt)
    (h : axial x (D.rank q-D.rank p)=0) (pos : 0<axial x u) :
    0 ≤ test x (q-p) * wedge u (D.rank q-D.rank p) := by
  let w := D.rank q-D.rank p
  change w.1-x*w.2=0 at h
  have v : 0 ≤ (q.1-p.1)*w.1+(q.2-p.2)*w.2 := D.monotone_rank p q
  rw [sub_eq_zero.mp h] at v
  change 0 < u.1-x*u.2 at pos
  change 0 ≤ ((q.1-p.1)*x+(q.2-p.2))*(u.1*w.2-u.2*w.1)
  rw [sub_eq_zero.mp h]
  linarith only [mul_nonneg pos.le v]

variable {D} {w a b : Pt} {i : D.Shot} {L : Filter ℝ} {p q : ℝ → Pt}
  {j : ℝ → D.Shot}
private theorem axial_limit {y : Pt} {x : ℝ} {u : ℝ → ℝ} {k : ℝ → Pt}
    (h : Tendsto u L (𝓝 x)) (g : Tendsto k L (𝓝 y)) :
    Tendsto (fun r => axial (u r) (k r)) L (𝓝 (axial x y)) :=
  g.fst_nhds.sub (h.mul g.snd_nhds)

private theorem secant_limit (lt : Tendsto (fun r => D.logbook (j r)) L (𝓝 (D.logbook i)))
    {u : ℝ → ℝ} (hu : Tendsto u L (𝓝 0)) :
    Tendsto (fun r => D.secant (j r) (D.quant (j r).val+u r)) L (𝓝 (D.tangent i.val)) := by
  have b : Tendsto (fun r => D.quant (j r).val+u r) L (𝓝 (D.quant i.val)) :=
    by simpa only [logbook,add_zero] using lt.snd_nhds.fst_nhds.add hu
  rw [←D.secant_eval]
  exact continuous_eval.continuousAt.tendsto.comp (lt.snd_nhds.snd_nhds.prodMk_nhds b)

private theorem seek (le : L ≤ 𝓝[>] 0) (lt : Tendsto (fun r => D.logbook (j r)) L (𝓝 (D.logbook i)))
    (rt : Tendsto (fun r => r⁻¹ • (D.probe (j r) - w)) L (𝓝 b))
    (ta : Trace D.rank w L p a) :
    ∃ u : ℝ → ℝ, Tendsto u L (𝓝 0) ∧ ∀ᶠ r in L,
      D.quant (j r).val + u r ∈ Ioo (0:ℝ) 1 ∧
      axial (D.x (j r).val.1) (D.rank (p r) - D.sweep.path ((j r).val.1,D.quant (j r).val+u r)) = 0 := by
  let X (r : ℝ) := D.x (j r).val.1
  let x := D.x i.val.1
  let t (r : ℝ) := D.quant (j r).val
  let c := axial x (D.tangent i.val)
  have cp : 0 < c := i.property.2.2.2.1
  let M := (|axial x (a-b)|+1)/c
  have mp : 0<M := by unfold M; positivity
  have me : M*c=|axial x (a-b)|+1 := div_mul_cancel₀ _ cp.ne'
  have hx : Tendsto X L (𝓝 x) := lt.fst_nhds
  have ht : Tendsto t L (𝓝 (D.quant i.val)) := lt.snd_nhds.fst_nhds
  have zr : Tendsto (fun r => r) L (𝓝 0) := tendsto_id.mono_left (le.trans nhdsWithin_le_nhds)
  have pr : ∀ᶠ r in L, 0<r := le self_mem_nhdsWithin
  let g (r u : ℝ) := axial (X r) (D.rank (p r)-D.sweep.path ((j r).val.1,t r+u))
  have ends (d : ℝ) :
      Tendsto (fun r => r⁻¹ * g r (d*r)) L (𝓝 (axial x (a-b)-d*c)) := by
    have hl := secant_limit lt (show Tendsto (fun r => d*r) L (𝓝 0) by
      simpa using zr.const_mul d)
    apply ((axial_limit hx (Tendsto.sub ta rt)).sub ((axial_limit hx hl).const_mul d)).congr'
    filter_upwards [pr] with r hr
    unfold g t
    rw [D.secant_path,←smul_sub,sub_sub_sub_cancel_right]
    simp only [map_smul,map_sub,map_add,smul_eq_mul]
    field_simp
    ring
  have l : 0 < axial x (a-b)-(-M)*c := by linarith [neg_le_abs (axial x (a-b))]
  have h : axial x (a-b)-M*c < 0 := by linarith [le_abs_self (axial x (a-b))]
  have hit : ∀ᶠ r in L, ∃ v, v ∈ Icc (-M*r) (M*r) ∧ g r v = 0 := by
    filter_upwards [pr,(ends (-M)).eventually (lt_mem_nhds l),
      (ends M).eventually (gt_mem_nhds h)] with r hr hr₁ hr₂
    have ht' : Continuous (g r) :=
      (axial (X r)).continuous.comp (continuous_const.sub
        ((D.sweep.lip _).continuous.comp (continuous_const.add continuous_id)))
    have hs := intermediate_value_Icc' (f:=g r) (mul_le_mul_of_nonneg_right
      (neg_le_self mp.le) hr.le) ht'.continuousOn
    exact hs ⟨nonpos_of_mul_nonpos_right hr₂.le (inv_pos.mpr hr),
      nonneg_of_mul_nonneg_right hr₁.le (inv_pos.mpr hr)⟩
  choose u hu using fun r : ℝ => (show ∃ v : ℝ,
      (∃ b,b ∈ Icc (-M*r) (M*r) ∧ g r b=0) → v ∈ Icc (-M*r) (M*r) ∧ g r v=0 from by
        by_cases h : ∃ b,b ∈ Icc (-M*r) (M*r) ∧ g r b=0
        · exact ⟨_,fun _ => h.choose_spec⟩
        exact ⟨0,fun hh => (h hh).elim⟩)
  have e := hit.mono (fun r hr => hu r hr)
  have u0 : Tendsto u L (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun r => -M*r) L (𝓝 0) by simpa using zr.const_mul (-M))
      (show Tendsto (fun r => M*r) L (𝓝 0) by simpa using zr.const_mul M)
      (e.mono fun _ t => t.1.1) (e.mono fun _ t => t.1.2)
  have ut : Tendsto (fun r => t r+u r) L (𝓝 (D.quant i.val)) := by simpa using ht.add u0
  exact ⟨u,u0,(ut.eventually (isOpen_Ioo.mem_nhds i.property.1)).and (e.mono fun _ a => a.2)⟩

private theorem compare_mark (le : L ≤ 𝓝[>] 0)
    (lt : Tendsto (fun r => D.logbook (j r)) L (𝓝 (D.logbook i)))
    (rt : Tendsto (fun r => r⁻¹ • (D.probe (j r) - w)) L (𝓝 b))
    (ta : Trace D.rank w L p a) :
    ∃ d : ℝ → ℝ, Tendsto d L (𝓝 (wedge (D.tangent i.val) (a-b))) ∧
      ∀ᶠ r in L, 0 ≤ (test (D.x (j r).val.1) (p r) - D.y (j r).val.1) * d r := by
  obtain ⟨u,ut,eq⟩ := seek le lt rt ta
  let V (r : ℝ) := D.secant (j r) (D.quant (j r).val+u r)
  let d (r : ℝ) := wedge (V r) (r⁻¹ • (D.rank (p r)-D.probe (j r)))
  have t : Tendsto V L (𝓝 (D.tangent i.val)) := secant_limit lt ut
  have g : Tendsto (fun r => r⁻¹ • (D.rank (p r)-D.probe (j r))) L (𝓝 (a-b)) := by
    simpa only [←smul_sub,sub_sub_sub_cancel_right] using Tendsto.sub ta rt
  refine ⟨d,(t.fst_nhds.mul g.snd_nhds).sub (t.snd_nhds.mul g.fst_nhds),?_⟩
  have hx : Tendsto (fun r => D.x (j r).val.1) L (𝓝 (D.x i.val.1)) := lt.fst_nhds
  have pr : ∀ᶠ r in L, 0<r := le self_mem_nhdsWithin
  filter_upwards [eq,pr,(axial_limit hx t).eventually (lt_mem_nhds i.property.2.2.2.1)]
    with r h hr vp
  let y := (j r).val.1
  let T := D.quant (j r).val+u r
  let P := move (D.x y) (D.y y) (D.select y T)
  have rp : D.rank P = D.probe (j r)+u r • V r := ((D.line y).2 _ h.1).trans (D.secant_path _ _)
  have axis : axial (D.x y) (D.rank (p r)-D.rank P)=0 := by
    rw [show D.rank P = D.sweep.path (y,T) from (D.line y).2 T h.1]
    exact h.2
  have z := D.at_touch P (p r) (D.x y) (V r) axis vp
  have ty : test (D.x y) (p r-P) = test (D.x y) (p r) - D.y y := by
    simp only [test,Prod.fst_sub,Prod.snd_sub,P,move]
    ring
  rw [ty] at z
  have de : d r = r⁻¹ * wedge (V r) (D.rank (p r)-D.rank P) := by
    rw [rp]
    simp only [d,wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add]
    ring
  rw [de,mul_left_comm]
  exact mul_nonneg (inv_pos.mpr hr).le z

theorem compare_shot (i : D.Shot) (hi : D.probe i = w)
    (reach : Reaches D.probe D.logbook w) :
    Compares D.rank w (D.x i.val.1) (D.tangent i.val) := by
  intro L inst p q a b le ta tb h
  let v := D.tangent i.val
  let c := (2:ℝ)⁻¹ • (a+b)
  obtain ⟨j,jr,jt⟩ := reach i hi c
  obtain ⟨f,ft,fe⟩ := compare_mark le (jt.mono_left le) (jr.mono_left le) ta
  obtain ⟨g,gt,ge⟩ := compare_mark le (jt.mono_left le) (jr.mono_left le) tb
  have p1 : wedge v (a-c) < 0 := by
    simp only [c,v,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
      Prod.snd_add,smul_eq_mul] at h ⊢
    linarith
  have p2 : 0 < wedge v (b-c) := by
    simp only [c,v,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
      Prod.snd_add,smul_eq_mul] at h ⊢
    linarith
  refine ⟨fun r => D.x (j r).val.1,(jt.mono_left le).fst_nhds,?_⟩
  filter_upwards [fe,ge,ft.eventually (gt_mem_nhds p1),gt.eventually (lt_mem_nhds p2)]
    with r f1 g1 f2 g2
  have a1 := nonpos_of_mul_nonneg_left f1 f2
  have a2 := nonneg_of_mul_nonneg_left g1 g2
  simp only [test,Prod.fst_sub,Prod.snd_sub] at a1 a2 ⊢
  linarith
end
end Rect101.Shift.Cut.Sight.Cloud
