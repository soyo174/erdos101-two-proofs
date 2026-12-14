import EscapeQuad101
import RectExit101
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

omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace Y]
  [Nonempty Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem Chart.free {x : Y → ℝ} {β : Measure Y}
    (h : Chart x l P) (ro : Rows β x l) (df : Diffuse β l P) (r : ℝ) :
    β {i | x i = r} = 0 := by
  have nz : ¬ ∃ c : ℝ, P s = c • P t := by
    rintro ⟨c,k⟩
    have p := h.inj ro (show P s = P (c • t) by rw [k,map_smul])
    simpa [s,t] using congrArg Prod.fst p
  simp_rw [← h.first]
  exact df (P s) nz r

theorem Model.feed (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0)
    (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → E) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1) :
    ∀ᵐ z ∂L.μ.map L.Γ, (∀ r, L.labels z {i | L.x i = r} = 0) →
      Spans (L.labels z) F →
      ∀ J : Model E,
      (∀ B : Pt →L[ℝ] E, (∀ᵐ y ∂L.labels z, F y (B (dir (L.x y))) = 0) → B ∈ J.L) →
      (∀ y B, B ∈ J.L → F y (B (dir (L.x y))) = 0) →
      (∃ B : Pt →L[ℝ] E, ∀ᵐ a ∂L.labels z, F a (B (dir (L.x a))) = U a) ∧
      (U = 0 → ∃ q ∈ J.space, 0 < L.μ {i | G (L.Γ i) =
        q (move (L.x i.1) (L.y i.1) (L.s i.1 i.2))}) := by
  filter_upwards [L.exits nz ch my F U V G mg eq] with z hz
  intro dif sp J test along
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  refine hz dif sp J.space ?_ ?_ ?_
  · intro p hp q hq a r h _ _
    exact J.plus hp hq a r h (fun _ => rfl)
  · intro p hp y a
    have b := J.along (along y) hp (move (L.x y) (L.y y) 0) a
    have k : move (L.x y) (L.y y) 0 + a • dir (L.x y) = move (L.x y) (L.y y) a := by
      ext <;> simp [move,dir,sub_eq_add_neg]
    rw [k] at b
    exact b
  · exact fun cv op f hf h => J.kernel test cv op f hf h

/-- First exit: linear plus x times linear, and (for zero drift)
positive incidence mass with a single affine slope. -/
theorem Chart.exits
    (h : Chart L.x l P) (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0)
    (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (U V : C(Y,ℝ)) (G : Pt → D) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, l i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * U i.1) :
    ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l → Diffuse (L.labels z) l P →
      (∃ a b, ∀ᵐ i ∂L.labels z, U i = l i a + L.x i * l i b) ∧
      (U = 0 → ∃ (a : D) (c : ℝ), 0 < L.μ {i | G (L.Γ i) =
        c • P (move (L.x i.1) (L.y i.1) (L.s i.1 i.2)) + a}) := by
  filter_upwards [Model.feed nz ch my U V G mg eq] with z hz
  intro ro dif
  obtain ⟨⟨B,b⟩,k⟩ := hz (h.free ro dif) (h.spans ro dif) (basic P (h.inj ro))
    (h.test ro dif) (h.along ro)
  constructor
  · refine ⟨B s,-B t,?_⟩
    filter_upwards [b] with i hi
    rw [←hi,dir_eq,map_sub,map_smul,smul_eq_mul,map_neg,sub_eq_add_neg,mul_neg]
  · intro zero
    obtain ⟨q,hq,mq⟩ := k zero
    obtain ⟨c,R,hR,a,hc⟩ := (basic P (h.inj ro)).coeff hq
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hR
    refine ⟨a,r,mq.trans_le (measure_mono fun i hi => ?_)⟩
    rw [mem_ofPred_eq] at hi ⊢
    rw [hi,hc]
    change c • (0:D) + _ = _
    rw [smul_zero,zero_add]
    rfl

/- Second exit: a single quadratic formula on a positive set of
original incidences. The assumptions are at one good chart center,
not a connected system of representatives over all centers. -/
omit [ProperSpace D] [MeasurableSpace D] [BorelSpace D] in
theorem Lift.exits
    (h : Lift L.x l P F A) (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0)
    (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (my : Measurable L.y) (V : C(Y,ℝ)) (G : Pt → E) (mg : Measurable G)
    (eq : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1) :
    ∀ᵐ z ∂L.μ.map L.Γ, Rows (L.labels z) L.x l → Diffuse (L.labels z) l P →
      ∃ (a b d : D) (c : ℝ), 0 < L.μ {i |
        V i.1 = l i.1 a + L.x i.1 * l i.1 b + L.y i.1 * l i.1 d + c * (L.y i.1)^2} := by
  have e : ∀ᵐ i ∂L.μ, F i.1 (G (L.Γ i)) = V i.1 - L.s i.1 i.2 * (0:C(Y,ℝ)) i.1 := by
    simpa using eq
  filter_upwards [Model.feed nz ch my 0 V G mg e] with z hz
  intro ro dif
  obtain ⟨q,hq,mq⟩ := (hz (h.base.free ro dif) (h.spans ro dif)
    (h.frame ro dif) (h.test ro dif) (h.along ro dif)).2 rfl
  obtain ⟨c,B,hB,u,hq⟩ := (h.frame ro dif).coeff hq
  obtain ⟨d,rfl⟩ := hB
  obtain ⟨a,b,rfl⟩ := h.full u
  refine ⟨a,b,d,c,mq.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [eq] with i hi
  intro k
  change G (L.Γ i) = q (move (L.x i.1) (L.y i.1) (L.s i.1 i.2)) at k
  change V i.1 = l i.1 a + L.x i.1 * l i.1 b + L.y i.1 * l i.1 d + c * (L.y i.1)^2
  rw [←hi,k,hq]
  let p := move (L.x i.1) (L.y i.1) (L.s i.1 i.2)
  change F i.1 (c • A (P p) p + (A d p + (A a t + A b s))) = _
  have line : lvl (L.x i.1) p = L.y i.1 := by simp [p,lvl,move]
  rw [map_add,map_smul,smul_eq_mul,h.obs,map_add,h.obs,map_add,h.last,h.first,h.base i.1,line]
  ring
end Mom101.Escape.Jet
