import ApertureNimbusKernel101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i j : Fin 4}
variable {x y : C(L,ℝ)} {d : ℕ}
open Burst.Meter (facade trio)
variable {E : Type} [TopologicalSpace E] [SecondCountableTopology E] [Nonempty E]
  {l : L → E → ℝ}
open TopologicalSpace
open ProbabilityTheory
variable {G : E → Plane × L → ℝ} {θ α : ℝ} {a : ℝ≥0∞} {π : Row L → Plane}

def sharp (π : Row L → Plane) (g : Plane × L → ℝ) (i j : Fin 4)
    (θ : ℝ) : Set (Row L) := {w | g (π w, w i) = 0 ∧ θ < |g (π w, w j)|}

omit [Nonempty L] in
theorem dense_tint [CompactSpace L] (μ : Measure (Row L)) [IsFiniteMeasure μ]
    (pc : Continuous π) (c : Continuous (Function.uncurry G))
    (ap : 0 < α) (i j : Fin 4) (θ : ℝ) (e : E)
    (h : a < μ (sharp π (G e) i j θ)) :
    ∃ k : ℕ, a < μ (tint π (G (denseSeq E k)) i j α θ) := by
  let O : Set (E × Row L) := {q | q.2 ∈ tint π (G q.1) i j α θ}
  have cg (l : Fin 4) : Continuous (fun q : E × Row L =>
      G q.1 (π q.2, q.2 l)) :=
    c.comp (continuous_fst.prodMk
      ((pc.comp continuous_snd).prodMk ((continuous_apply l).comp continuous_snd)))
  have op : IsOpen O := (isOpen_lt (cg i).abs continuous_const).inter
    (isOpen_lt continuous_const (cg j).abs)
  have big : a < μ (tint π (G e) i j α θ) := by
    refine h.trans_le (measure_mono ?_)
    rintro w ⟨z,hi⟩
    exact ⟨by simpa [z] using ap,hi⟩
  have ce : Continuous (G e) := c.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,sub,cp,large⟩ := (tint_open pc ce i j α θ).measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) big
  have below : {e} ×ˢ K ⊆ O := by
    rintro ⟨v,w⟩ ⟨eq,inK⟩
    change v = e at eq
    subst v
    exact sub inK
  obtain ⟨u,v,ou,_,eu,kv,pick⟩ := generalized_tube_lemma isCompact_singleton cp op below
  obtain ⟨k,km⟩ := (denseRange_denseSeq E).exists_mem_open ou ⟨e,singleton_subset_iff.mp eu⟩
  exact ⟨k,large.trans_le (measure_mono fun w wm => pick (show (denseSeq E k,w) ∈ u ×ˢ v from
    ⟨km,kv wm⟩))⟩

theorem vanish {c : ℝ≥0∞} (h : ∀ B : ℕ, 0 < B → c ≤ (B : ℝ≥0∞)⁻¹) : c = 0 := by
  by_contra ne
  obtain ⟨B,lt⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr ne)
  have bp : 0 < B := by
    by_contra! ng
    simp [Nat.eq_zero_of_le_zero ng] at lt
  exact not_lt.mpr (h B bp) (ENNReal.inv_lt_iff_inv_lt.mpr lt)

theorem Panel.estimate [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D)
    (u : Season A ss tt f) {F : Plane → Plane} (mf : Measurable F)
    (c : Continuous (Function.uncurry G))
    (h : ∀ e, Cohering A tt f X (fun w i => G e (location x y w, w i)))
    {ρ : Kernel Plane (Row L)} [IsFiniteKernel ρ]
    (raw : volume ⊗ₘ ρ = (u.γ : Measure (Row L)).map (fun w => (F (location x y w),w)))
    (tp : 0 < θ) (ap : a ≠ 0) (i j : Fin 4) :
    ∀ᵐ z ∂volume, ∀ e, ρ z (sharp (location x y) (G e) i j θ) ≤ a := by
  let M := {z | ¬ ∀ e, ρ z (sharp (location x y) (G e) i j θ) ≤ a}
  rw [ae_iff]
  change volume M = 0
  suffices a * volume M = 0 from (mul_eq_zero.mp this).resolve_left ap
  apply vanish
  intro B bp
  obtain ⟨α,pos,rule⟩ := p.tints u bp tp i j
  let T := fun k : ℕ => tint (location x y) (G (denseSeq E k)) i j α θ
  have pc := location_continuous x y
  have cg (k : ℕ) : Continuous (G (denseSeq E k)) :=
    c.comp (continuous_const.prodMk continuous_id)
  have mt (k : ℕ) : MeasurableSet (T k) := (tint_open pc (cg k) i j α θ).measurableSet
  have prim : M ⊆ ⋃ k, {z | a < ρ z (T k)} := by
    intro z hz
    obtain ⟨e,good⟩ := not_forall.mp hz
    exact mem_iUnion.mpr (dense_tint (ρ z) pc c pos i j θ e (lt_of_not_ge good))
  refine (mul_le_mul_right (measure_mono prim) a).trans
    (conditional_cost _ pc.measurable mf raw T mt ?_ a)
  intro n
  exact spray _ pc _ (rule (fun k : Fin n => G (denseSeq E k.val))
    (fun k => cg k.val) (fun k => h (denseSeq E k.val)))

end
end Aperture101.Motion.Nimbus
