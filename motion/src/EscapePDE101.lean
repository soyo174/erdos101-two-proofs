import EscapeBlur101
import Mathlib.Analysis.Calculus.ContDiff.Convolution
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {g : Pt → E}

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {F : C(Y,E →L[ℝ] ℝ)}
  {a : Y → Pt} {R : Pt × Y → ℝ} {d : ℝ} [MeasurableSpace E] [BorelSpace E] {u : Y → ℝ}

def Offset (R : Pt × Y → ℝ) (a : Y → Pt) (u : Y → ℝ) : Prop :=
  ∀ z i, ∀ t : ℝ, R (z + t • a i,i) - R (z,i) = u i * t

def PDE (K : Set Pt) (β : Measure Y) (a : Y → Pt) (F : C(Y,E →L[ℝ] ℝ))
    (u : Y → ℝ) (d : ℝ) (f : Pt → E) : Prop :=
  ∀ᵐ y ∂β, ∀ z ∈ K, F y (fderiv ℝ f z (a y)) = -d * u y

theorem Affine.smooth (p : Affine Q β a F g R d) (mg : Measurable g)
    (sp : Spans β F) (x : Y → ℝ) (dif : ∀ t : ℝ, β {y | x y = t} = 0)
    (cr : ∀ i j, x i ≠ x j → Cross (a i) (a j))
    (cp : IsCompact Q) (bounded : ∃ N, ∀ t ∈ Q, ∀ y, ‖R (t,y)‖ ≤ N)
    (off : Offset R a u)
    {K : Set Pt} (ck : IsCompact K) (ki : K ⊆ interior Q) :
    ∃ f : ℕ → Pt → E, (∀ n, ContDiff ℝ (2:ℕ) (f n)) ∧
      (∀ᵐ z ∂area K, Tendsto (fun n => f n z) atTop (𝓝 (g z))) ∧
      (∀ᶠ n in atTop, PDE K β a F u d (f n)) := by
  obtain ⟨δ,hδ,h⟩ := ck.exists_cthickening_subset_open isOpen_interior ki
  let J := cthickening δ K
  have cj : IsCompact J := ck.cthickening
  have kj : K ⊆ interior J := (self_subset_thickening hδ _).trans
    (interior_maximal (thickening_subset_cthickening δ _) isOpen_thickening)
  obtain ⟨L,hL⟩ := p.local_bound mg sp x dif cr cp bounded cj h
  let g₀ := J.indicator g
  have m := cj.measurableSet
  have ig : Integrable g₀ := by
    apply (integrable_indicator_iff m).mpr
    exact (integrableOn_const cj.measure_lt_top.ne).mono' mg.aestronglyMeasurable hL
  refine ⟨fun n => blurred (candle n) g₀, fun n => blur_smooth _ ig,?_,?_⟩
  · filter_upwards [ae_restrict_mem ck.measurableSet,ae_restrict_of_ae (blur_conv ig)] with z hz h'
    rwa [show g₀ z = g z from indicator_of_mem (interior_subset (kj hz)) g] at h'
  · filter_upwards [candCore ck kj] with n hn
    filter_upwards [p] with y hy z hz
    obtain ⟨S,hs,eq⟩ := hy
    have mk : ∀ᵐ t ∂area J, t ∈ S ∩ J :=
      (ae_restrict_of_ae_restrict_of_subset (h.trans interior_subset) hs).and
        (ae_restrict_mem m)
    refine blur_flat ig m mk ?_ (hn hz)
    intro s hs t ht k hk
    rw [show g₀ s = g s from indicator_of_mem hs.2 _, show g₀ t = g t from indicator_of_mem ht.2 _]
    have f := eq s hs.1 t ht.1 k hk
    have e := off s y k
    rw [←hk] at e
    linear_combination f - d * e

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem PDE.linear {f : Pt → E}
    (p : PDE S β a F u d f) (ne : S.Nonempty) (nd : d ≠ 0) :
    ∃ L : Pt →L[ℝ] E, ∀ᵐ y ∂β, F y (L (a y)) = u y := by
  obtain ⟨z,hz⟩ := ne
  refine ⟨(-d)⁻¹ • fderiv ℝ f z,?_⟩
  filter_upwards [p] with y hy
  rw [smul_apply,map_smul,smul_eq_mul,hy z hz,
    ←mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr nd),one_mul]


theorem Affine.linear (p : Affine Q β a F g R d) (mg : Measurable g)
    (sp : Spans β F) (x : Y → ℝ) (dif : ∀ t : ℝ, β {y | x y = t} = 0)
    (cr : ∀ i j, x i ≠ x j → Cross (a i) (a j))
    (cp : IsCompact Q) (bounded : ∃ N, ∀ t ∈ Q, ∀ y, ‖R (t,y)‖ ≤ N)
    (off : Offset R a u) (ne : (interior Q).Nonempty) (nd : d ≠ 0) :
    ∃ L : Pt →L[ℝ] E, ∀ᵐ y ∂β, F y (L (a y)) = u y := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨_,_,_,s⟩ := p.smooth mg sp x dif cr cp bounded off isCompact_singleton
    (singleton_subset_iff.mpr hz)
  obtain ⟨_,h⟩ := s.exists
  exact h.linear (singleton_nonempty _) nd

end Mom101.Escape
