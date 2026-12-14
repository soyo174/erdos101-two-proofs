import RectWindow101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
  [CompactSpace A] [SecondCountableTopology A] [Nonempty A]
  {Φ : Pt → Pt} {z : Pt}


/-- A full-measure eventually-true property surpasses any fixed
sub-full confidence threshold. No measurability hypothesis is needed. -/
theorem beat {m : Measure Pt} {S : ℕ → Set Pt}
    {l : ENNReal} (h : l < m univ) (a : ∀ᵐ x ∂m, ∀ᶠ n in atTop, x ∈ S n) :
    ∀ᶠ n in atTop, l < m (S n) := by
  let D := fun n => {x | ∀ i ≥ n, x ∈ S i}
  have d : Monotone D := fun _ _ h _ hx _ hn => hx _ (h.trans hn)
  have e : m univ ≤ m (⋃ n, D n) := by
    apply measure_mono_ae
    filter_upwards [a] with x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp hx
    exact fun _ => mem_iUnion.mpr ⟨N,hN⟩
  rw [d.measure_iUnion] at e
  obtain ⟨N,hN⟩ := lt_iSup_iff.mp (h.trans_le e)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans_le (measure_mono (fun _ hx => hx n hn))

namespace Pool
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  {L : Pool A Φ} {C : Chart Φ z} {r : ℕ → ℝ} {o : Pt} {Q : Set Pt}
  {E : Equation L W}

def hit (E : Equation L W) (z o : Pt) (ρ : ℝ) (P : C(Pt,W)) (δ : ℝ) :=
  {x : Pt | ‖E.G (z + ρ • (x-o)) - P (E.ψ (z + ρ • (x-o)))‖ ≤ δ}

def fixup (P Q : C(Pt,W)) (p : Pt) (h H : ℝ) : C(Pt,W) :=
  ⟨fun y => P y + H • Q (h⁻¹ • (y-p)),by fun_prop⟩

def Stable (S : Set C(Pt,W)) : Prop :=
  ∀ P ∈ S, ∀ R ∈ S, ∀ p : Pt, ∀ h H : ℝ, 0 < h → 0 < H → fixup P R p h H ∈ S

namespace Fit
variable (T : Fit E C r)

omit [BorelSpace A] [CompactSpace A] [ProperSpace W] [BorelSpace W] [Nonempty A] [SecondCountableTopology A] in
theorem hit_iff (n : ℕ) (x : Pt) (δ : ℝ) :
    x ∈ hit E z o (r n) (T.poly n) (T.H n * δ) ↔ ‖T.scaled o n x‖ ≤ δ := by
  rw [scaled,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (T.pos n)).le, inv_mul_le_iff₀ (T.pos n)]
  exact Iff.rfl

omit [BorelSpace A] [CompactSpace A] [ProperSpace W] [BorelSpace W] [Nonempty A] [SecondCountableTopology A] in
theorem edited (n : ℕ) (x : Pt) (R : C(Pt,W)) (δ : ℝ) :
    x ∈ hit E z o (r n) (fixup (T.poly n) R C.p (C.h (r n)) (T.H n)) (T.H n * δ) ↔
    ‖T.scaled o n x - R ((C.h (r n))⁻¹ • (E.ψ (z + r n • (x-o)) - C.p))‖ ≤ δ := by
  let w := z + r n • (x-o)
  let a := R ((C.h (r n))⁻¹ • (E.ψ w - C.p))
  change ‖E.G w - (T.poly n (E.ψ w) + T.H n • a)‖ ≤ _ ↔
    ‖(T.H n)⁻¹ • T.residual n w - a‖ ≤ _
  rw [sub_add_eq_sub_sub]
  have t : (T.H n)⁻¹ • T.residual n w - a =
      (T.H n)⁻¹ • (T.residual n w - T.H n • a) := by
    rw [smul_sub,inv_smul_smul₀ (T.pos n).ne']
  rw [t,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (T.pos n)).le,inv_mul_le_iff₀ (T.pos n)]
  exact Iff.rfl

end Fit

omit [ProperSpace W] [BorelSpace W] in
/-- Claim a new fit of any small positive normalized radius if the
scaled sequence approaches one fixed polynomial in the linearized chart.
The competing fit is evaluated in physical coordinates, not rank coordinates. -/
theorem improvement (E : Equation L W) :
    ∀ᵐ z ∂L.μ.map L.Γ, ∀ (C : Chart Φ z) {o : Pt} {Q : Set Pt},
      IsCompact Q → Q ⊆ Metric.closedBall o 1 →
      ∀ {l : ENNReal}, l < volume Q →
      ∀ {r : ℕ → ℝ}, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      ∀ T : Fit E C r, ∀ (S : Set C(Pt,W)), Stable S → (∀ n, T.poly n ∈ S) →
      ∀ R ∈ S, ∀ {s : ℕ → ℕ}, StrictMono s →
        (∀ᵐ x ∂volume.restrict Q, Tendsto (fun n => T.scaled o (s n) x)
          atTop (𝓝 (R (C.M (x-o))))) →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ᶠ n in atTop, ∃ P ∈ S, l < volume.restrict Q (hit E z o (r n) P (T.H n * δ)) := by
  filter_upwards [window E] with z hz
  intro C o Q cq sub l hl r hr sr T S stable poly R hR s hs tend δ hδ
  obtain ⟨u,hu,finite⟩ := hz C cq sub (fun n => hr (s n)) (sr.comp hs.tendsto_atTop)
  let k := s ∘ u
  have hk : Tendsto k atTop atTop := (hs.comp hu).tendsto_atTop
  let comp (n) := fixup (T.poly n) R C.p (C.h (r n)) (T.H n)
  have h : ∀ᵐ x ∂volume.restrict Q, ∀ᶠ n in atTop,
      x ∈ hit E z o (r (k n)) (comp (k n)) (T.H (k n) * δ) := by
    filter_upwards [finite,tend] with x q t
    have a := (t.comp hu.tendsto_atTop).sub (R.continuous.continuousAt.tendsto.comp q)
    rw [sub_self] at a
    filter_upwards [(a.norm.eventually_lt_const (by rw [norm_zero]; exact hδ))] with n hn
    exact (T.edited _ _ R δ).mpr hn.le
  have hh := beat (m := volume.restrict Q) (l := l)
    (by rwa [Measure.restrict_apply_univ]) h
  have pos : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sr,Eventually.of_forall hr⟩
  intro bad
  obtain ⟨n,b,c,p⟩ := (hh.and ((hk.eventually bad).and
    (hk.eventually (pos.eventually C.pos)))).exists
  exact c ⟨_,stable _ (poly _) R hR C.p _ _ p (T.pos _),b⟩

end Pool
end Sight
end
end Rect101.Shift.Cut
