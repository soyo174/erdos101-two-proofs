import EscapeArea101
open MeasureTheory Set Filter Topology Rect101 Rect101.Shift
open scoped BoundedContinuousFunction
noncomputable section
namespace Mom101.Escape

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  {Q Ω : Set Pt} {B C W H : ℝ}
  {K : ℕ → Pt → Measure X} [∀ j z, IsFiniteMeasure (K j z)]

theorem extract_split [Nonempty X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (R : Frame X) (p : C(X,Y)) (x U V : Test Y) (β : Measure Y) [IsFiniteMeasure β]
    (r1 : R.u = U.comp p) (r2 : R.v = V.comp p)
    (trans : ∀ i j, x (p i) ≠ x (p j) → R.det (i,j) ≠ 0)
    (dif : ∀ t : ℝ, β {i | x i = t} = 0)
    (hw : 0 ≤ W) (hh : 0 ≤ H) (op : IsOpen Ω) (inside : rect W H ⊆ Ω)
    (cq : IsCompact Q) (sub : Q ⊆ interior (rect W H))
    (full : ∀ᵐ z ∂area Q, z ∈ interior Q) (nq : (interior Q)ᶜ.Nonempty)
    (hk : ∀ j, Measurable (K j))
    (bk : ∀ j, ∀ᵐ z ∂area Q, (K j z).real univ ≤ B)
    (bb : β.real univ ≤ B)
    (marg : ∀ b : Test Y, Tendsto (fun j => ∫ z in Q, ‖obs (K j) (b.comp p) z - ∫ y, b y ∂β‖)
      atTop (𝓝 0))
    (rep : ∀ f g, ∃ C : ℝ, 0 ≤ C ∧ price R B C f ∧ price R B C g ∧
       Nonempty (Presented Ω Q R K C f) ∧ Nonempty (Presented Ω Q R K C g))
    (F : C(Y,E →L[ℝ] ℝ)) (u : Test X) (b : Pt → Test X) (G : ℕ → Pt → E)
    {c : ℕ → ℝ} {d : ℝ} (sp : Spans β F)
    (onGraph : ∀ j, ∀ᵐ z ∂area Q, On (K j z) u (F.comp p) (b z) (c j) (G j z))
    (hc : Tendsto c atTop (𝓝 d)) {l : ENNReal} {D : ℝ}
    (mg : ∀ j, Measurable (G j)) (h : ∀ j, l ≤ area Q {z | ‖G j z‖ ≤ D}) :
    ∃ T : Pt → Measure X, (∀ z, IsFiniteMeasure (T z)) ∧ Measurable T ∧
      (∀ z, (T z).real univ ≤ B) ∧ (∀ᵐ z ∂area Q, (T z).map p = β) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ f : Test X, Tendsto (fun j => ∫ z in Q, (obs (K (s j)) f z - obs T f z)^2)
        atTop (𝓝 0)) ∧
      (∀ᵐ z ∂area Q, ∀ f : Test X, Tendsto (fun j => obs (K (s j)) f z)
        atTop (𝓝 (obs T f z))) ∧
      MeasurableSet (region T u) ∧ l ≤ area Q (region T u) ∧
      Split (area Q) T p u F b (G ∘ s) d := by
  let : IsFiniteMeasure (area Q) := ⟨by simpa [area] using cq.measure_lt_top (μ := volume)⟩
  obtain ⟨T,ft,ht,bt,label,s,hs,strong,weak⟩ :=
    extract R p x U V β r1 r2 trans dif hw hh op inside cq sub full nq hk bk bb marg rep
  let : ∀ z, IsFiniteMeasure (T z) := ft
  refine ⟨T,ft,ht,bt,label,s,hs,strong,weak,?_⟩
  exact divide (K := fun j => K (s j)) (c := c ∘ s) ht label weak sp
    (fun j => onGraph (s j)) (hc.comp hs.tendsto_atTop)
    (fun j => mg (s j)) (fun j => h (s j))

end Mom101.Escape
