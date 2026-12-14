import EscapeCompare101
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

/-- Positive-mass vector fits for both lifts simultaneously. Retaining
the vector identity, rather than only its scalar projection, keeps the
ability to compare coefficients at every angle of the reference sheet. -/
theorem Lift.vpair (h : Lift L.x l P F A)
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1)
    (mass : L.μ ≠ 0)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ w v : Four D, ∃ S : Set (Y × ℝ), 0 < L.μ S ∧ ∀ i ∈ S,
      let p := move (L.x i.1) (L.y i.1) (L.s i.1 i.2)
      represent A P p v = A (G (L.Γ i)) t + p.1 • represent A P p w ∧
      U i.1 = F i.1 (represent A P p w) ∧ V i.1 = F i.1 (represent A P p v) := by
  obtain ⟨B,_,mB,_,e⟩ := h.raised nz ch my U V G mg eq good
  obtain ⟨ψ,mp,c⟩ := L.inverse ch
  let C (z : Pt) := A (G z) t + (ψ z).1 • B z
  have mC : Measurable C := by
    have k : Continuous (fun d => A d t) := A.continuous.clm_apply continuous_const
    exact (k.measurable.comp mg).add (mp.fst.smul mB)
  have fit (r : ℝ) : ∃ w, 0 < L.μ {i | B (L.Γ i) + r • C (L.Γ i) =
      represent A P (ψ (L.Γ i)) w} := by
    let H : Pt → E := fun z => B z + r • C z
    let W := U + r • V
    have mH : Measurable H := mB.add (measurable_const.smul mC)
    have qH : ∀ᵐ i ∂L.μ, F i.1 (H (L.Γ i)) = W i.1 := by
      filter_upwards [e,eq,c] with i hi he hc
      have k : F i.1 (C (L.Γ i)) = V i.1 := by
        unfold C
        rw [map_add,h.last,map_smul,smul_eq_mul,hi.1,hc,he]
        exact sub_add_cancel _ _
      change F i.1 (B (L.Γ i) + r • C (L.Γ i)) = _
      rw [map_add,map_smul,hi.1,k]; rfl
    obtain ⟨w,t⟩ := h.vexit nz ch my W H mH qH mass good
    refine ⟨w,t.trans_le (measure_mono_ae ?_)⟩
    filter_upwards [c] with i hi f
    change B (L.Γ i) + r • C (L.Γ i) = represent A P (ψ (L.Γ i)) w
    rw [hi]
    exact f
  obtain ⟨w,v,pos⟩ := pair_vectors (A := A) (P := P) (m := L.μ)
    (mp.comp L.gm) (mB.comp L.gm) (mC.comp L.gm) fit
  refine ⟨w,v,_,pos.trans_le (measure_mono_ae ?_),fun i hi => hi⟩
  filter_upwards [e,eq,c] with i hi he hc
  rintro ⟨a,b⟩
  change B (L.Γ i) = represent A P (ψ (L.Γ i)) w at a
  change A (G (L.Γ i)) t + (ψ (L.Γ i)).1 • B (L.Γ i) = represent A P (ψ (L.Γ i)) v at b
  rw [hc] at a b
  rw [←a,←b,map_add,map_smul,h.last,hi.1,he,smul_eq_mul]
  exact ⟨rfl,rfl,(sub_add_cancel _ _).symm⟩

theorem Lift.projective (h : Lift L.x l P F A)
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1)
    (mass : L.μ ≠ 0)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ (a b d : D) (u v c : ℝ), 0 < L.μ {i |
      U i.1 = l i.1 a + u * L.y i.1 + L.x i.1 * (l i.1 d + c * L.y i.1) ∧
      V i.1 = l i.1 b + v * L.y i.1 + L.y i.1 * (l i.1 d + c * L.y i.1)} := by
  obtain ⟨w,v,S,pos,fit⟩ := h.vpair nz ch my U V G mg eq mass good
  have : (ae L.μ).NeBot := ae_neBot.mpr mass
  obtain ⟨_,ro,dif⟩ := (ae_of_ae_map L.gm.aemeasurable good).exists
  obtain ⟨i,hi,inj⟩ := slopes pos (sparse_slope nz ch)
  let p (j : Fin 4) :=
    move (L.x (i j).1) (L.y (i j).1) (L.s (i j).1 (i j).2)
  obtain ⟨c0,a,b,c,ha,hb,hc⟩ := h.base.agree ro dif (p := p) (w := w) (v := v)
    inj (fun j => h.coef ro dif (fit (i j) (hi j)).1)
  refine ⟨w.1,v.1 + a • P s,w.2.1,c,b,v.2.2.2,
    pos.trans_le (measure_mono ?_)⟩
  intro j hj
  let q := move (L.x j.1) (L.y j.1) (L.s j.1 j.2)
  have k : lvl (L.x j.1) q = L.y j.1 := by simp [q,lvl,move]
  obtain ⟨_,u,r⟩ := fit j hj
  change U j.1 = F j.1 (represent A P q w) at u
  change V j.1 = F j.1 (represent A P q v) at r
  rw [mem_ofPred_eq,u,r,h.read,h.read,k,ha,sub_eq_iff_eq_add.mp hb,sub_eq_iff_eq_add.mp hc,c0]
  simp only [map_add,map_smul,h.base.last,h.base.first,smul_eq_mul]
  constructor <;> ring

/-- Conditional projective normal form with one common scalar factor on
a positive submeasure of the given incidences. Both lifts and the
measurable coefficient field for the second lift are internal. -/
theorem Chart.projective (h : Chart L.x l P)
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0) (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1)
    (mass : L.μ ≠ 0)
    (good : ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l ∧ Diffuse (L.labels z) l P) :
    ∃ (a b d : D) (u v c : ℝ), 0 < L.μ {i |
      U i.1 = l i.1 a + u * L.y i.1 + L.x i.1 * (l i.1 d + c * L.y i.1) ∧
      V i.1 = l i.1 b + v * L.y i.1 + L.y i.1 * (l i.1 d + c * L.y i.1)} := by
  have : FiniteDimensional ℝ D := FiniteDimensional.of_locallyCompactSpace ℝ
  let y := Classical.arbitrary Y
  let m := l y
  have : ProperSpace (Chart.W m) := FiniteDimensional.proper ℝ _
  exact (Chart.canonical L.x l P m (h.last y) h).projective nz ch my U V G mg eq mass good
end Mom101.Escape.Jet
