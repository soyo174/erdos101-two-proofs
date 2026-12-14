import EscapeAngles101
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

def represent (A : D →L[ℝ] Pt →L[ℝ] E) (P : Pt →L[ℝ] D)
    (p : Pt) : Four D →ₗ[ℝ] E where
  toFun w := A w.1 t + A w.2.1 s + A w.2.2.1 p + w.2.2.2 • A (P p) p
  map_add' w w' := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_apply,add_smul]; abel
  map_smul' c w := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_apply,smul_eq_mul,
      RingHom.id_apply,smul_add,smul_smul]

omit [CompactSpace Y] [Nonempty Y] [BorelSpace Y] [SecondCountableTopology Y] 
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
theorem Lift.read (h : Lift L.x l P F A) (p : Pt) (y : Y) (w : Four D) :
    F y (represent A P p w) =
    l y w.1 + L.x y * l y w.2.1 + lvl (L.x y) p * l y w.2.2.1 + w.2.2.2 * lvl (L.x y) p ^ 2 := by
  change F y (A w.1 t + A w.2.1 s + A w.2.2.1 p + w.2.2.2 • A (P p) p) = _
  rw [map_add,map_add,map_add,map_smul,h.last,h.first,h.obs,h.obs,h.base y,smul_eq_mul,sq]

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
theorem Lift.vexit
    (h : Lift L.x l P F A) (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0)
    (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (V : C(Y,ℝ)) (G : Pt → E) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1)
    (mass : L.μ ≠ 0)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ w : Four D, 0 < L.μ {i | G (L.Γ i) =
      represent A P (move (L.x i.1) (L.y i.1) (L.s i.1 i.2)) w} := by
  have : (ae L.μ).NeBot := ae_neBot.mpr mass
  have e : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * (0:C(Y,ℝ)) i.1 := by
    simpa using eq
  obtain ⟨i,⟨ro,dif⟩,hz⟩ := (ae_of_ae_map L.gm.aemeasurable
    (good.and (Model.feed nz ch my 0 V G mg e))).exists
  obtain ⟨q,hq,mq⟩ := (hz (h.base.free ro dif) (h.spans ro dif)
    (h.frame ro dif) (h.test ro dif) (h.along ro dif)).2 rfl
  obtain ⟨c,B,hB,u,hq⟩ := (h.frame ro dif).coeff hq
  obtain ⟨d,rfl⟩ := hB
  obtain ⟨a,b,rfl⟩ := h.full u
  refine ⟨(a,b,d,c),mq.trans_le (measure_mono fun j e => ?_)⟩
  rw [mem_ofPred_eq] at e ⊢
  rw [e,hq]
  let p := move (L.x j.1) (L.y j.1) (L.s j.1 j.2)
  change c • A (P p) p + (A d p + (A a t + A b s)) =
    A a t + A b s + A d p + c • A (P p) p
  abel

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
/-- Different slopes of the pencil can be found on events of positive
overlap even if we assume no regularity of the selected coefficient data. -/
theorem pair_vectors {X : Type} [MeasurableSpace X] {m : Measure X} [SFinite m]
    {p : X → Pt} (mp : Measurable p)
    {B C : X → E} (b : Measurable B) (c : Measurable C)
    (fits : ∀ r : ℝ, ∃ w, 0 < m {i | B i + r • C i = represent A P (p i) w}) :
    ∃ w v, 0 < m {i | B i = represent A P (p i) w ∧ C i = represent A P (p i) v} := by
  choose a h using fits
  let S (r : ℝ) := {i | B i + r • C i = represent A P (p i) (a r)}
  have ms (r : ℝ) : MeasurableSet (S r) := by
    have f : Continuous (fun y : Pt => represent A P y (a r)) := by
      change Continuous (fun y : Pt => A (a r).1 t + A (a r).2.1 s +
        A (a r).2.2.1 y + (a r).2.2.2 • A (P y) y)
      fun_prop
    exact measurableSet_eq_fun (b.add (measurable_const.smul c)) (f.measurable.comp mp)
  obtain ⟨r,w,ne,hit⟩ : ∃ r w : ℝ, r ≠ w ∧ 0 < m (S r ∩ S w) := by
    by_contra! e
    have z := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := m)
      (fun r => (ms r).nullMeasurableSet)
      (fun r w ne => nonpos_iff_eq_zero.mp (e r w ne))
    rw [show {r | 0 < m (S r)} = univ from Set.eq_univ_of_forall h] at z
    exact not_countable_univ z
  let d := (r-w)⁻¹ • (a r - a w)
  refine ⟨a r - r • d,d,hit.trans_le (measure_mono ?_)⟩
  intro i hi
  have u : B i + r • C i = represent A P (p i) (a r) := hi.1
  have v : B i + w • C i = represent A P (p i) (a w) := hi.2
  have g : C i = represent A P (p i) d := by
    simp only [d,map_smul,map_sub,←u,←v,add_sub_add_left_eq_sub,←sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr ne)]
  refine ⟨?_,g⟩
  rw [map_sub,map_smul,←g,←u,add_sub_cancel_right]
end Mom101.Escape.Jet
