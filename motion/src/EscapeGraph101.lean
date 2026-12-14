import EscapeWeak101

/-! The scalar shift cⱼ b(x) is retained in the finite graph. It is
suppressed only after multiplication by ‖Gⱼ‖⁻¹ on an escaping sequence. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace Mom101.Escape

variable {X Y E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : ℕ → Measure X} {T : Measure X} [∀ j, IsFiniteMeasure (K j)] [IsFiniteMeasure T]
  {u : Test X} {F : C(X,E →L[ℝ] ℝ)} {b : Test X} {G : ℕ → E} {c : ℕ → ℝ} {d : ℝ}


def On (T : Measure X) (u : Test X) (F : C(X,E →L[ℝ] ℝ))
    (b : Test X) (d : ℝ) (g : E) : Prop :=
  ∀ᵐ x ∂T, u x = crush (F x g + d * b x)

def Ends (T : Measure X) (u : Test X) (F : C(X,E →L[ℝ] ℝ)) : Prop :=
  ∃ e : E, ‖e‖ = 1 ∧ ∀ᵐ x ∂T, F x e ≠ 0 → |u x| = 1

def Spans (T : Measure X) (F : C(X,E →L[ℝ] ℝ)) : Prop :=
  ∀ e, (∀ᵐ x ∂T, F x e = 0) → e = 0

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure T] in
theorem On.unique {g h : E} (span : Spans T F)
    (one : On T u F b d g) (two : On T u F b d h) : g = h := by
  apply sub_eq_zero.mp
  apply span
  filter_upwards [one,two] with x hx hy
  rw [map_sub]
  exact sub_eq_zero.mpr (add_right_cancel (crush_inj (hx.symm.trans hy)))

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure T] in
theorem On.interior {g : E} (one : On T u F b d g) : ∀ᵐ x ∂T, |u x| < 1 :=
  one.mono fun _ hx => hx.symm ▸ crush_lt _

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure T] in
theorem Ends.positive (span : Spans T F) (h : Ends T u F) :
    T {x | |u x| = 1} ≠ 0 := by
  obtain ⟨e,he,w⟩ := h
  intro z
  have d : ∀ᵐ x ∂T, |u x| ≠ 1 := by
    rw [ae_iff]
    simpa using z
  have eq := span e <| by
    filter_upwards [d,w] with x hx hx'
    exact not_ne_iff.mp (hx ∘ hx')
  simp [eq] at he

theorem finite
    (weak : ∀ f : Test X, Tendsto (fun j => ∫ x, f x ∂K j) atTop (𝓝 (∫ x, f x ∂T)))
    (onGraph : ∀ j, On (K j) u F b (c j) (G j)) (hc : Tendsto c atTop (𝓝 d))
    {g : E} (hg : Tendsto G atTop (𝓝 g)) : On T u F b d g := by
  let φ : C((E × ℝ) × X,ℝ) := ⟨fun w => u w.2 - crush (F w.2 w.1.1 + w.1.2 * b w.2),
    (u.continuous.comp continuous_snd).sub <| crush_continuous.comp <|
      ((F.continuous.comp continuous_snd).clm_apply continuous_fst.fst).add
        (continuous_fst.snd.mul (b.continuous.comp continuous_snd))⟩
  have q := varying φ (hg.prodMk_nhds hc) weak fun j =>
    (onGraph j).mono fun _ e => sub_eq_zero.mpr e
  exact q.mono fun _ e => sub_eq_zero.mp e

theorem escape [ProperSpace E]
    (weak : ∀ f : Test X, Tendsto (fun j => ∫ x, f x ∂K j) atTop (𝓝 (∫ x, f x ∂T)))
    (onGraph : ∀ j, On (K j) u F b (c j) (G j)) (hc : Tendsto c atTop (𝓝 d))
    (hg : Tendsto (fun j => ‖G j‖) atTop atTop) : Ends T u F := by
  let a j := ‖G j‖⁻¹
  let e j := a j • G j
  have h : ∀ᶠ j in atTop, ‖e j‖ = 1 := by
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with j hj
    exact (norm_smul_of_nonneg (inv_nonneg.mpr hj.le) _).trans (inv_mul_cancel₀ hj.ne')
  have h' : ∀ᶠ j in atTop, e j ∈ sphere (0:E) 1 := h.mono fun j hj => by
    simpa [mem_sphere] using hj
  obtain ⟨v,hv,s,hs,lim⟩ := (isCompact_sphere (0:E) 1).isSeqCompact.subseq_of_frequently_in
    h'.frequently
  have la : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hg
  have lc : Tendsto (fun j => a j * c j) atTop (𝓝 0) := by simpa using la.mul hc
  let φ : C((ℝ × E × ℝ) × X,ℝ) := ⟨fun w =>
    (1 - |u w.2|) * (F w.2 w.1.2.1 + w.1.2.2 * b w.2) - w.1.1 * u w.2,
    ((continuous_const.sub (u.continuous.comp continuous_snd).abs).mul <|
      ((F.continuous.comp continuous_snd).clm_apply continuous_fst.snd.fst).add
        (continuous_fst.snd.snd.mul (b.continuous.comp continuous_snd))).sub
          (continuous_fst.fst.mul (u.continuous.comp continuous_snd))⟩
  have q := varying (K := fun j => K (s j)) φ
    ((la.comp hs.tendsto_atTop).prodMk_nhds (lim.prodMk_nhds (lc.comp hs.tendsto_atTop)))
    (fun f => (weak f).comp hs.tendsto_atTop) <| by
      intro j
      filter_upwards [onGraph (s j)] with x hx
      change (1 - |u x|) * (F x (a (s j) • G (s j)) + a (s j) * c (s j) * b x)
        - a (s j) * u x = 0
      rw [map_smul,smul_eq_mul,mul_assoc _ (c _), ← mul_add,
        mul_left_comm,hx,crush_rel,sub_self]
  refine ⟨v,by simpa [mem_sphere] using hv,?_⟩
  filter_upwards [q] with x hx
  intro hne
  have hzero : (1 - |u x|) * F x v = 0 := by simpa [φ] using hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)).symm

end Mom101.Escape
