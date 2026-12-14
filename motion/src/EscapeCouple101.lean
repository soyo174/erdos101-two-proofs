import EscapePencil101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  {Φ : Pt → Pt} {L : Pool Y Φ} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} {F : C(Y,E →L[ℝ] ℝ)} {A : D →L[ℝ] Pt →L[ℝ] E}

theorem Lift.raised (h : Lift L.x l P F A)
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ B C : Pt → E, Measurable B ∧ Measurable C ∧
      ∀ᵐ i ∂L.μ, F i.1 (B (L.Γ i)) = U i.1 ∧ F i.1 (C (L.Γ i)) = V i.1 := by
  have rep : ∀ᵐ z ∂L.μ.map L.Γ, Spans (L.labels z) F ∧ ∃ e, ∀ᵐ y ∂L.labels z, F y e = U y := by
    filter_upwards [good,h.base.exits nz ch my U V G mg eq] with z gz dz
    obtain ⟨a,b,e⟩ := (dz gz.1 gz.2).1
    refine ⟨h.spans gz.1 gz.2,A a t + A b s,?_⟩
    filter_upwards [e] with y hy
    rw [map_add,h.last,h.first,hy]
  obtain ⟨B,mB,qB⟩ := choose_coeff L.labels _ F U rep
  have qb : ∀ᵐ i ∂L.μ, F i.1 (B (L.Γ i)) = U i.1 := by
    refine pool_pull (L := L) (p := fun p => F p.2 (B p.1) = U p.2) ?_ qB
    have c : Continuous (fun p : Y × E => F p.1 p.2) :=
      (F.continuous.comp continuous_fst).clm_apply continuous_snd
    exact measurableSet_eq_fun
      (c.measurable.comp (measurable_snd.prodMk (mB.comp measurable_fst)))
      (U.continuous.measurable.comp measurable_snd)
  obtain ⟨p,mp,k⟩ := L.inverse ch
  refine ⟨B, fun z => A (G z) t + (p z).1 • B z, mB,?_,?_⟩
  · have c : Continuous (fun d => A d t) := A.continuous.clm_apply continuous_const
    exact (c.measurable.comp mg).add (mp.fst.smul mB)
  filter_upwards [qb,eq,k] with i hi he r
  refine ⟨hi,?_⟩
  rw [map_add,h.last,map_smul,smul_eq_mul,hi,r,he]
  exact sub_add_cancel _ _

theorem Lift.coupled (h : Lift L.x l P F A)
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1)
    (mass : L.μ ≠ 0)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ a b : Four D, 0 < L.μ {i |
      U i.1 = formula l L.x L.y i.1 a ∧ V i.1 = formula l L.x L.y i.1 b} := by
  obtain ⟨B,C,mB,mC,e⟩ := h.raised nz ch my U V G mg eq good
  have m (a : Four D) : Measurable (fun i : Y × ℝ => formula l L.x L.y i.1 a) := by
    change Measurable (fun i : Y × ℝ => l i.1 a.1 + L.x i.1 * l i.1 a.2.1 +
      L.y i.1 * l i.1 a.2.2.1 + a.2.2.2 * L.y i.1^2)
    have w (b : D) : Measurable (fun i : Y × ℝ => l i.1 b) :=
      (l.continuous.clm_apply (continuous_const (y := b))).measurable.comp measurable_fst
    exact (((w _).add ((L.x.continuous.measurable.comp measurable_fst).mul (w _))).add
      ((my.comp measurable_fst).mul (w _))).add
      (measurable_const.mul ((my.comp measurable_fst).pow_const _))
  refine pencil (X := Y × ℝ) (Z := Four D) (μ := L.μ) (U := fun i => U i.1) (V := fun i => V i.1) (fun i => formula l L.x L.y i.1) m (U.continuous.measurable.comp measurable_fst)
    (V.continuous.measurable.comp measurable_fst) ?_
  intro r
  let H : Pt → E := fun z => B z + r • C z
  let W := U + r • V
  have mH : Measurable H := mB.add (measurable_const.smul mC)
  have qH : ∀ᵐ i ∂L.μ, F i.1 (H (L.Γ i)) = W i.1 := by
    filter_upwards [e] with i hi
    change F i.1 (B (L.Γ i) + r • C (L.Γ i)) = _
    rw [map_add,map_smul,hi.1,hi.2]; rfl
  have : (ae L.μ).NeBot := ae_neBot.mpr mass
  obtain ⟨i,⟨ro,dif⟩,q⟩ := (ae_of_ae_map L.gm.aemeasurable
    (good.and (h.exits nz ch my W H mH qH))).exists
  obtain ⟨a,b,d,c,mq⟩ := q ro dif
  exact ⟨(a,b,d,c),mq⟩
end Mom101.Escape.Jet
