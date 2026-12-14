import EscapeCycle101
import RectPairAC101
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

namespace Pack
variable {γ : Measure (Fin 4 → Y)} {R : Cloud Y}

def pos (R : Cloud Y) (w : Fin 4 → Y) := R.rank (R.point (w 0,w 1))

def orient (R : Cloud Y) (w : Fin 4 → Y) :=
  (∀ i j, i < j → R.x (w i) + 1 ≤ R.x (w j)) ∧
    ∃ s t, ∀ i, R.y (w i) = s * R.x (w i) + t


omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] [BorelSpace Y] in
lemma orient.inj {w} (h : orient R w) : Function.Injective (fun i => R.x (w i)) := by
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (by linarith [h.1 i j lt])
  · exact eq
  · exact False.elim (by linarith [h.1 j i gt])

omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] [BorelSpace Y] in
lemma orient.slope {w} (h : orient R w) (i j) (ne : i ≠ j) :
    R.cross (w i,w j) = R.cross (w 0,w 1) ∧
    R.point (w i,w j) = R.point (w 0,w 1) := by
  obtain ⟨s,t,line⟩ := h.2
  have e (a b : Fin 4) (k : a ≠ b) : R.cross (w a,w b) = s := by
    apply (div_eq_iff (sub_ne_zero.mpr (h.inj.ne (Ne.symm k)))).mpr
    dsimp
    rw [line,line];ring
  have q := e 0 1 (by decide)
  exact ⟨(e i j ne).trans q.symm,by
    simp only [Cloud.point,move,e i j ne,q,line]; ring_nf⟩

omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] [BorelSpace Y] in
lemma orient.same {w} (h : orient R w) (i : Fin 4) :
    (R.rank ∘ R.point) (edge i w) = pos R w :=
  congrArg R.rank (h.slope _ _ (distinct i)).2

omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y] [BorelSpace Y]
    [MetricSpace Y] in
lemma at_fiber {K : Kernel Pt (Fin 4 → Y)} [IsFiniteKernel K] {r : (Fin 4 → Y) → Pt}
    (mr : Measurable r) (raw : volume ⊗ₘ K = γ.map (fun w => (r w,w)))
    {p : (Fin 4 → Y) → Prop} (q : ∀ᵐ w ∂γ, p w) :
    ∀ᵐ z ∂volume, ∀ᵐ w ∂K z, p w := by
  have s : (volume ⊗ₘ K).map Prod.snd = γ := by
    rw [raw,Measure.map_map measurable_snd (mr.prodMk measurable_id')]
    exact Measure.map_id
  have g : ∀ᵐ w ∂(volume ⊗ₘ K).map Prod.snd, p w := s.symm ▸ q
  exact Measure.ae_ae_of_ae_compProd (p := fun a => p a.2)
    (ae_of_ae_map measurable_snd.aemeasurable g)

omit [CompactSpace Y] [Nonempty Y] [SecondCountableTopology Y]
    [MeasurableSpace D] [BorelSpace D] [ProperSpace D] in
lemma readout {U V : C(Y,ℝ)} (q : Fits R (edges γ) l U V) :
    ∃ (a b d : D) (u v c : ℝ) (i : Fin 4), 0 < γ {w |
      U (w i) = l (w i) a + u * R.y (w i) + R.x (w i) * (l (w i) d + c * R.y (w i)) ∧
      V (w i) = l (w i) b + v * R.y (w i) + R.y (w i) * (l (w i) d + c * R.y (w i))} := by
  obtain ⟨a,b,d,u,v,c,h⟩ := q
  refine ⟨a,b,d,u,v,c,frequent (P := fun y =>
    U y = l y a + u * R.y y + R.x y * (l y d + c * R.y y) ∧
    V y = l y b + v * R.y y + R.y y * (l y d + c * R.y y)) ?_ h⟩
  have m := R.my
  exact (measurableSet_eq_fun U.continuous.measurable (by fun_prop)).inter
    (measurableSet_eq_fun V.continuous.measurable (by fun_prop))

end Pack
end Mom101.Escape.Jet
