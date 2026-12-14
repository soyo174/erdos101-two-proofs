import EscapeDrop101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift Rect101.Shift.Cut
open Rect101.Shift.Cut.Sight ProbabilityTheory
noncomputable section
namespace Mom101.Escape.Jet
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace D] [MeasurableSpace D] [BorelSpace D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

  {x : Y → ℝ} {β : Measure Y} {l : C(Y,D →L[ℝ] ℝ)}
  {P : Pt →L[ℝ] D} 
variable {X : Type} [MeasurableSpace X] {η : Measure X} {u : X → Pt} {v : X → Y}
    {w : X → ℝ} {κ : Kernel Pt Y} [IsFiniteKernel κ] {G : Pt → D}

structure Layer (u : X → Pt) (v : X → Y) (w : X → ℝ) (η : Measure X)
    (x : Y → ℝ) (l : C(Y,D →L[ℝ] ℝ))
    (κ : Kernel Pt Y) (G : Pt → D) : Prop where
  raw : volume ⊗ₘ κ = η.map (fun i => (u i,v i))
  eq : ∀ᵐ i ∂η, l (v i) (G (u i)) = w i
  mg : Measurable G
  flags : ∀ᵐ z ∂η.map u, Flags (κ z) x l

theorem Layer.trim (L : Layer u v w η x l κ G)
    (mu : Measurable u) (mv : Measurable v)
    (ac : η.map u ≪ volume) (f : Pt → D) (mf : Measurable f) (e : D →L[ℝ] ℝ)
    (dead : ∀ (δ : Measure X) (_ : δ ≤ η)
       (ρ : Kernel Pt Y) [IsFiniteKernel ρ] (b : Pt → e.ker),
       Layer u v w δ x (lower l e) ρ b → δ = 0) :
    ∀ᵐ z ∂η.map u, e (f z) ≠ 0 → κ z {y | l y (f z) = 0} = 0 := by
  let H := {p : Pt × Y | e (f p.1) ≠ 0 ∧ l p.2 (f p.1) = 0}
  have mh : MeasurableSet H := by
    have a : Measurable (fun p : Pt × Y => e (f p.1)) :=
      e.continuous.measurable.comp (mf.comp measurable_fst)
    have b : Measurable (fun p : Pt × Y => l p.2 (f p.1)) := by fun_prop
    exact (measurableSet_eq_fun a measurable_const).compl.inter
      (measurableSet_eq_fun b measurable_const)
  let δ := η.restrict ((fun i => (u i,v i)) ⁻¹' H)
  have sub : δ ≤ η := Measure.restrict_le_self
  have raw := cut_raw mh mu mv L.raw
  have le : δ.map u ≤ η.map u := Measure.map_mono sub mu
  obtain ⟨b,mb,hb⟩ := reduce_coeff l e mf L.mg
  have eq : ∀ᵐ i ∂δ, l (v i) (G (u i)) = w i := ae_restrict_of_ae L.eq
  have vzero (z : Pt) (nz : cut κ mh z ≠ 0) : e (f z) ≠ 0 := by
    by_contra h
    have em : Prod.mk z ⁻¹' H = ∅ := by ext; simp [H,h]
    exact nz (by rw [cut_apply,em,Measure.restrict_empty])
  have cut_eq (z : Pt) (nz : e (f z) ≠ 0) :
      cut κ mh z = (κ z).restrict {y | l y (f z) = 0} := by
    rw [cut_apply]; congr 1; ext; simp [H,nz]
  have d0 : δ = 0 := by
    refine dead δ sub (cut κ mh) b ⟨raw,?_,mb,?_⟩
    · filter_upwards [eq,ae_restrict_mem (mh.preimage (mu.prodMk mv))] with i he hi
      exact (hb (u i) hi.1 (v i) hi.2).trans he
    · filter_upwards [(Measure.absolutelyContinuous_of_le le).ae_le L.flags,
        sampled mu mv raw] with z hz hn
      rw [cut_eq z (vzero z hn)]
      exact hz.down _
  have zero : ∀ᵐ z ∂volume, cut κ mh z = 0 :=
    Measure.compProd_eq_zero_iff.mp (raw.trans (by change δ.map _ = 0; rw [d0]; simp))
  filter_upwards [ac.ae_le zero] with z hz ne
  rw [cut_eq z ne] at hz
  exact Measure.restrict_eq_zero.mp hz

end Mom101.Escape.Jet
