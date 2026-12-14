import RectStream101

/-! Transfer a piecewise constant coefficient approximation on a family
of leaves to the two small local measures required before convolution. -/
namespace Rect101.Shift
open MeasureTheory Set Filter Topology
noncomputable section

variable {Ω : Set Pt} {C : ℝ}

abbrev Stream.foot (s : Stream) := Function.uncurry s.γ
abbrev Stream.law (s : Stream) := s.m.prod (volume : Measure ℝ)
abbrev Stream.vx (s : Stream) := onBand s.a s.b s.w (fun i t => (s.v i t).1)
abbrev Stream.vy (s : Stream) := onBand s.a s.b s.w (fun i t => (s.v i t).2)

/-- An actual bounded vector density, with an integral representation
on the parameter space of a family of piecewise weighted leaves.
Neither input weight p,q has to be piecewise constant. -/
structure Leaf (Ω : Set Pt) (C : ℝ) where
  s : Stream
  X : Fn
  Y : Fn
  ix : Integrable X
  iy : Integrable Y
  bx : ∀ᵐ z ∂volume, |X z| ≤ C
  byy : ∀ᵐ z ∂volume, |Y z| ≤ C
  p : s.ι × ℝ → ℝ
  q : s.ι × ℝ → ℝ
  ip : Integrable p s.law
  iq : Integrable q s.law
  px : ∀ u, LocalTest Ω u → (∫ z, u z * X z) = ∫ i, u (s.foot i) * p i ∂s.law
  py : ∀ u, LocalTest Ω u → (∫ z, u z * Y z) = ∫ i, u (s.foot i) * q i ∂s.law

namespace Leaf
variable (F : Leaf Ω C)

def gap (t : F.s.ι × ℝ) := |F.p t - F.s.vx t| + |F.q t - F.s.vy t|

theorem gap_pos (t : F.s.ι × ℝ) : 0 ≤ F.gap t := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem gap_int : Integrable F.gap F.s.law :=
  (F.ip.sub F.s.ix).abs.add (F.iq.sub F.s.iy).abs

def spent := (F.s.law.withDensity (fun t => ENNReal.ofReal (F.gap t))).map F.s.foot

instance finiteSpent : IsFiniteMeasure F.spent := by
  have := isFiniteMeasure_withDensity_ofReal F.gap_int.hasFiniteIntegral
  unfold spent
  infer_instance

def loss := ∫ t in F.s.foot ⁻¹' Ω, F.gap t ∂F.s.law

theorem spent_mass (hΩ : MeasurableSet Ω) : (F.spent.restrict Ω).real univ = F.loss := by
  unfold loss spent Measure.real
  rw [Measure.restrict_apply_univ,Measure.map_apply F.s.mγ hΩ,
    withDensity_apply _ (hΩ.preimage F.s.mγ), integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall F.gap_pos) F.gap_int.integrableOn.aestronglyMeasurable]

theorem spent_test {u : Fn} (h : LocalTest Ω u) :
    (∫ z in Ω, u z ∂F.spent) = ∫ t, u (F.s.foot t) * F.gap t ∂F.s.law := by
  unfold spent
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    by_contra hne; exact hz (h.supp (subset_tsupport u hne))),
    integral_map F.s.mγ.aemeasurable h.reg.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      F.gap_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun i => by
    dsimp only [Stream.foot]
    rw [ENNReal.toReal_ofReal (F.gap_pos i),smul_eq_mul,mul_comm]

theorem cover {u : Fn} (h : LocalTest Ω u) :
    |charges F.X F.s.A u| + |charges F.Y F.s.B u| ≤ ∫ z in Ω, u z ∂F.spent := by
  have i (a : F.s.ι × ℝ → ℝ) (j : Integrable a F.s.law) :
      Integrable (fun t => u (F.s.foot t) * a t) F.s.law := by
    obtain ⟨_,K⟩ := h.cp.exists_bound_of_continuous h.reg.continuous
    exact j.bdd_mul (h.reg.continuous.measurable.comp F.s.mγ).aestronglyMeasurable
      (Eventually.of_forall fun t => K _)
  have x := i _ F.ip
  have y := i _ F.iq
  have a := i _ F.s.ix
  have b := i _ F.s.iy
  unfold charges
  rw [F.px _ h,F.py _ h,F.spent_test h]
  change |(_ : ℝ) - (∫ t, u (F.s.foot t) * F.s.vx t ∂F.s.law)| +
    |(_ : ℝ) - (∫ t, u (F.s.foot t) * F.s.vy t ∂F.s.law)| ≤ _
  rw [← integral_sub x a,← integral_sub y b]
  refine (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs).trans ?_
  have dx := (x.sub a).abs
  have dy := (y.sub b).abs
  simp only [Pi.sub_def] at dx dy
  rw [← integral_add dx dy]
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only [gap,Stream.vx,Stream.vy]
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (h.pos _),mul_add]

def field : Rough Ω C where
  X := F.X
  Y := F.Y
  ix := F.ix
  iy := F.iy
  bx := F.bx
  byy := F.byy
  A := F.s.A
  B := F.s.B
  ν := F.spent.restrict Ω
  μ := F.s.endpoints Ω
  fν := inferInstance
  fμ := inferInstance
  cover _ h := F.cover h
  source _ h := F.s.source h

def tips := F.s.M *
  (F.s.m.real (F.s.P ⁻¹' Ω) + F.s.m.real (F.s.Q ⁻¹' Ω))

end Leaf

theorem leaf_bound {F : ℕ → Leaf Ω C} (op : IsOpen Ω)
    (err : Tendsto (fun j => (F j).loss) atTop (𝓝 0))
    (tips : Tendsto (fun j => (F j).tips) atTop (𝓝 0)) :
    Vanish (fun j => (F j).field) := by
  constructor
  · exact err.congr' (Eventually.of_forall fun j => ((F j).spent_mass op.measurableSet).symm)
  · exact tips.congr' (Eventually.of_forall fun j =>
      ((F j).s.endpoints_mass op.measurableSet).symm)

/-- Integrated leaf endpoint. No current, kernel, smoothed approximation or
measure with derivative hypotheses is required as input. The two payments
are the parameter-space L¹ discrepancy over the local preimage and the
scaled counts of both endpoints inside the open domain. -/
theorem leaf_div_curl {Q : Set Pt} {F G : ℕ → Leaf Ω C} {w a b c d : Fn} {W H L : ℝ}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hc : 0 ≤ C) (hl : 4 * (C+1) ≤ L)
    (op : IsOpen Ω) (inside : rect W H ⊆ Ω)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (closed : tsupport w ⊆ interior Q) (lw : Lip L w) (bw : ∀ z ∈ Q, |w z| ≤ L)
    (ef : Tendsto (fun j => (F j).loss) atTop (𝓝 0))
    (tf : Tendsto (fun j => (F j).tips) atTop (𝓝 0))
    (eg : Tendsto (fun j => (G j).loss) atTop (𝓝 0))
    (tg : Tendsto (fun j => (G j).tips) atTop (𝓝 0))
    (wf : WeakPair Q (fun j => (F j).field) a b)
    (wg : WeakPair Q (fun j => (G j).field) c d) :
    Tendsto (fun j => detTest Q w (F j).X (F j).Y (G j).X (G j).Y) atTop
      (𝓝 (detTest Q w a b c d)) :=
  rough_div_curl (F := fun j => (F j).field) (G := fun j => (G j).field)
    (W := W) (H := H) (C := C) (L := L) (w := w) (a := a) (b := b) (c := c) (d := d)
    hw hh hc hl op inside cq sub closed lw bw
    (leaf_bound (F := F) op ef tf) (leaf_bound (F := G) op eg tg) wf wg

end
end Rect101.Shift
