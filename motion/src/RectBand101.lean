import RectLayer101
namespace Rect101.Shift.Cut.Sight.Cloud
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

variable {σ τ : Measure A} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
  {C m δ r : ℝ}

/-- On a rank ball, one of the two role ranks has small oscillation. -/
def Narrow (σ : Measure A) (C δ : ℝ) (z : Pt) (r : ℝ) :=
  ∃ u : ℝ, ∀ p : Pt, D.rank p ∈ Metric.closedBall z r →
    |D.weight σ p - u| ≤ 4*C*D.ratio δ*r

theorem narrow (cp : 0<C) (dp : 0<δ) (rp : 0<r)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) (z : Pt) :
    D.Narrow σ C δ z r ∨ D.Narrow τ C δ z r := by
  by_cases h : D.Narrow σ C δ z r
  · exact .inl h
  right
  unfold Narrow at h
  push Not at h
  obtain ⟨p,hp,_⟩ := h 0
  obtain ⟨q,hq,d⟩ := h (D.weight σ p)
  let R := C * D.ratio δ * (r+r)
  have e : 4*C*D.ratio δ*r = R+R := by unfold R; ring
  rw [e] at d
  have pr : 0 < R := mul_pos (mul_pos cp (D.rp dp)) (add_pos rp rp)
  have cmp (a b : Pt) (ha : D.rank a ∈ Metric.closedBall z r)
      (hb : D.rank b ∈ Metric.closedBall z r) :
      |D.weight σ b-D.weight σ a| ≤ R ∨ |D.weight τ b-D.weight τ a| ≤ R := by
    have o : C*D.ratio δ*Dist.dist (D.rank b) (D.rank a) ≤ R :=
      mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ z).trans
        (add_le_add hb ha)) (mul_pos cp (D.rp dp)).le
    exact (D.either cp dp da db low high a b).imp (fun t => t.trans o) (fun t => t.trans o)
  have i := (cmp p q hp hq).resolve_left (by linarith)
  refine ⟨D.weight τ p,?_⟩
  intro v hv
  rw [e]
  rcases cmp p v hp hv with j | j
  · have m := (cmp v q hv hq).resolve_left (fun k => d.not_ge
      ((abs_sub_le _ (D.weight σ v) _).trans (add_le_add k j)))
    rw [abs_sub_comm] at m
    exact (abs_sub_le _ (D.weight τ q) _).trans (add_le_add m i)
  · exact j.trans (by linarith)

/-- Fubini on the independent lower clock. -/
theorem band (cp : 0<C) (dp : 0<δ) (rp : 0<r)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) (z : Pt)
    (n : D.Narrow σ C δ z r) :
    ((τ.prod σ).map (D.rank ∘ D.point)) (Metric.closedBall z r) ≤
      ENNReal.ofReal (32 * (C*D.ratio δ)^2 * r^2) := by
  obtain ⟨u,hu⟩ := n
  have ac : σ ≪ D.ν :=
    (Measure.absolutelyContinuous_of_le da).trans Measure.smul_absolutelyContinuous
  let W := D.rebase ac
  let R := 4*C*D.ratio δ*r
  let I := Icc (1-u-R) (1-u+R)
  let B := Metric.closedBall z r
  let T := (volume : Measure ℝ).restrict (Ioo 0 1)
  have mi : MeasurableSet I := measurableSet_Icc
  have eq : (τ.prod T).map W.spot = (τ.prod σ).map D.point := W.spot_push τ
  rw [← Measure.map_map D.mf D.mp,← eq,Measure.map_map D.mf W.spot_meas,
    Measure.map_apply (D.mf.comp W.spot_meas) measurableSet_closedBall,
    Measure.prod_apply_symm ((D.mf.comp W.spot_meas) measurableSet_closedBall)]
  refine le_trans (b := ∫⁻ t, I.indicator (fun _ => ENNReal.ofReal R) t ∂T) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hi : t ∈ I
    · rw [indicator_of_mem hi]
      exact D.layer cp dp ht ac db low high z
    rw [indicator_of_notMem hi]
    have h : ∀ᵐ b ∂τ, D.rank (W.spot (b,t)) ∉ B := by
      filter_upwards [high] with b hb
      intro mem
      have hlow : ∀ᵐ a ∂W.ν, W.x a < W.x b :=
        low.mono (fun a ha => show D.x a < D.x b by linarith)
      have w : t = 1 - D.weight σ (W.spot (b,t)) :=
        (W.minimal b ht).1.symm.trans (W.clock hlow _)
      have f : |D.weight σ (W.spot (b,t))-u| ≤ R := hu _ mem
      exact hi ⟨by linarith [(abs_le.mp f).2],by linarith [(abs_le.mp f).1]⟩
    rw [ae_iff] at h
    simp only [not_not] at h
    exact h.le
  · rw [lintegral_indicator mi,setLIntegral_const]
    refine (mul_le_mul_right (Measure.restrict_le_self I) (ENNReal.ofReal R)).trans ?_
    have pr := D.rp dp
    have pr' : 0 ≤ R := by unfold R; positivity
    rw [Real.volume_Icc,← ENNReal.ofReal_mul pr']
    apply ENNReal.ofReal_le_ofReal
    unfold R
    linarith

def flip : Cloud A where
  ν := D.ν
  prob := D.prob
  x := -D.x
  y := D.y
  my := D.my
  vert := by
    intro x
    simpa only [ContinuousMap.neg_apply,neg_eq_iff_eq_neg] using D.vert (-x)
  zero := by
    intro s z
    simpa only [ContinuousMap.neg_apply,neg_mul,mul_neg] using D.zero (-s) z
  K := D.K
  big := D.big
  bound := fun a => by simpa only [ContinuousMap.neg_apply,abs_neg] using D.bound a

def mirror : Pt →L[ℝ] Pt :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem reflect (p q : Pt) : Dist.dist (mirror p) (mirror q) = Dist.dist p q := by
  change Dist.dist (-p.1,p.2) (-q.1,q.2) = _
  rw [Prod.dist_eq,Prod.dist_eq,dist_neg_neg]

omit [BorelSpace A] in
theorem polarity (p : Pt) : D.flip.below (mirror p) = D.below p := by
  ext a
  simp [below,flip,mirror]

theorem mirror_rank (p : Pt) : D.flip.rank (mirror p) = mirror (D.rank p) := by
  change (∫ a in D.flip.below (mirror p), D.flip.normal a ∂D.ν) =
    mirror (∫ a in D.below p, D.normal a ∂D.ν)
  rw [D.polarity,← mirror.integral_comp_comm D.ig.integrableOn]
  rfl

omit [BorelSpace A] in
theorem mirror_point (i : A × A) : D.flip.point i = mirror (D.point i) := by
  have e : D.flip.cross i = -D.cross i := by
    change (D.y i.2-D.y i.1)/(-D.x i.2 - -D.x i.1) = _
    rw [show -D.x i.2 - -D.x i.1 = -(D.x i.2-D.x i.1) by ring,div_neg]
    rfl
  unfold point
  rw [e]
  change (-D.cross i,D.y i.1 - (-D.cross i)*(-D.x i.1)) = _
  rw [neg_mul_neg]
  rfl

theorem band_rev (cp : 0<C) (dp : 0<δ) (rp : 0<r)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) (z : Pt)
    (n : D.Narrow τ C δ z r) :
    ((σ.prod τ).map (D.rank ∘ D.point)) (Metric.closedBall z r) ≤
      ENNReal.ofReal (32 * (C*D.ratio δ)^2 * r^2) := by
  have n' : D.flip.Narrow τ C δ (mirror z) r := by
    obtain ⟨u,hu⟩ := n
    refine ⟨u,?_⟩
    intro p
    obtain ⟨p,rfl⟩ : ∃ q, p = mirror q :=
      ⟨mirror p,by ext <;> simp [mirror]⟩
    rw [D.mirror_rank,Metric.mem_closedBall,reflect,weight,D.polarity]
    exact hu p
  have l : ∀ᵐ a ∂τ, D.flip.x a ≤ -m-δ :=
    high.mono (fun a h => show -D.x a ≤ -m-δ by linarith)
  have h : ∀ᵐ b ∂σ, -m+δ ≤ D.flip.x b :=
    low.mono (fun b h => show -m+δ ≤ -D.x b by linarith)
  have p := D.flip.band cp dp rp db da l h (mirror z) n'
  have e : (D.flip.rank ∘ D.flip.point) ⁻¹' Metric.closedBall (mirror z) r =
      (D.rank ∘ D.point) ⁻¹' Metric.closedBall z r := by
    ext i
    rw [mem_preimage,Function.comp_apply,D.mirror_point,D.mirror_rank,Metric.mem_closedBall,reflect]
    rfl
  rw [Measure.map_apply (D.flip.mf.comp D.flip.mp) measurableSet_closedBall,e] at p
  rw [Measure.map_apply (D.mf.comp D.mp) measurableSet_closedBall]
  exact p

omit [BorelSpace A] in
theorem swap_point (i : A × A) (h : D.x i.1 ≠ D.x i.2) :
    D.point i.swap = D.point i := by
  have e : D.cross i.swap = D.cross i := by
    change (D.y i.1-D.y i.2)/(D.x i.1-D.x i.2) = (D.y i.2-D.y i.1)/(D.x i.2-D.x i.1)
    rw [← neg_sub (D.y i.2),← neg_sub (D.x i.2),neg_div_neg_eq]
  unfold point
  rw [e]
  have p : D.y i.2 - D.y i.1 = D.cross i * (D.x i.2-D.x i.1) :=
    (div_eq_iff (sub_ne_zero.mpr h.symm)).mp rfl
  exact Prod.ext rfl (show D.y i.2 - D.cross i*D.x i.2 = D.y i.1 - D.cross i*D.x i.1 by linarith)

theorem transpose (dp : 0<δ)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) :
    (τ.prod σ).map (D.rank ∘ D.point) = (σ.prod τ).map (D.rank ∘ D.point) := by
  rw [← Measure.prod_swap (μ := σ) (ν := τ),
    Measure.map_map (D.mf.comp D.mp) measurable_swap]
  apply Measure.map_congr
  have hh : ∀ᵐ i ∂σ.prod τ, D.x i.1 ≠ D.x i.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (D.mx.comp measurable_fst) (D.mx.comp measurable_snd)).compl).mpr
    filter_upwards [low] with a ha
    filter_upwards [high] with b hb
    exact show D.x a ≠ D.x b by linarith
  exact hh.mono (fun i hi => congrArg D.rank (D.swap_point i hi))

theorem disk (cp : 0<C) (dp : 0<δ) (rp : 0<r)
    (da : σ ≤ ENNReal.ofReal C • D.ν) (db : τ ≤ ENNReal.ofReal C • D.ν)
    (low : ∀ᵐ a ∂σ, D.x a ≤ m-δ) (high : ∀ᵐ b ∂τ, m+δ ≤ D.x b) (z : Pt) :
    ((σ.prod τ).map (D.rank ∘ D.point)) (Metric.closedBall z r) ≤
      ENNReal.ofReal (32 * (C*D.ratio δ)^2 * r^2) := by
  rcases D.narrow cp dp rp da db low high z with h|h
  · rw [← D.transpose dp low high]
    exact D.band cp dp rp da db low high z h
  · exact D.band_rev cp dp rp da db low high z h

end
end Rect101.Shift.Cut.Sight.Cloud
