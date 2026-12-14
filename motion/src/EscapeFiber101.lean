import EscapeStrip101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape
open ProbabilityTheory TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  {Q : Set Pt} {B : ℝ} {T : Pt → Measure X} [∀ z, IsFiniteMeasure (T z)]
  [Nonempty X] {β : Measure Y} [IsFiniteMeasure β]

structure Fibered (Q : Set Pt) (p : C(X,Y)) (β : Measure Y) (T : Pt → Measure X)
    (D : Kernel (Pt × Y) X) : Prop where
  law : ∀ᵐ z ∂area Q, ∀ f : Test X, ∀ b : Test Y,
    obs T ((b.comp p)*f) z = ∫ a, b a * (∫ x, f x ∂D (z,a)) ∂β
  supp : ∀ᵐ z ∂area Q, ∀ L : Y × X → Prop,
    MeasurableSet {x | L x} → (∀ᵐ x ∂T z, L (p x,x)) → ∀ᵐ a ∂β, ∀ᵐ x ∂D (z,a), L (a,x)

omit [IsFiniteMeasure β] in
theorem fibered (p : C(X,Y)) (ht : Measurable T) (bt : ∀ z, (T z).real univ ≤ B)
    (lab : ∀ᵐ z ∂area Q, (T z).map p = β) :
    ∃ D : Kernel (Pt × Y) X, IsMarkovKernel D ∧ Fibered Q p β T D := by
  let ι (x : X) := (p x,x)
  have mi : Measurable ι := p.continuous.measurable.prodMk measurable_id
  let ρ := (Extract.clip T ht B).map ι
  have hρ (z) : ρ z = (T z).map ι := by
    unfold ρ
    rw [Kernel.map_apply _ mi]
    change (if (T z).real univ ≤ B then T z else 0).map ι = _
    rw [if_pos (bt z)]
  have mρ : ∀ᵐ z ∂area Q, ρ.fst z = β := by
    filter_upwards [lab] with z hz
    rw [Kernel.fst_apply,hρ,Measure.map_map measurable_fst mi]
    exact hz
  refine ⟨ρ.condKernel,inferInstance,⟨?_,?_⟩⟩
  · filter_upwards [mρ] with z hz f b
    let g : Test (Y × X) := (b.comp ⟨Prod.fst,continuous_fst⟩)*(f.comp ⟨Prod.snd,continuous_snd⟩)
    have h := ProbabilityTheory.integral_condKernel (κ := ρ) z (cint (ρ z) g)
    rw [hz,hρ,integral_map mi.aemeasurable g.continuous.aestronglyMeasurable] at h
    simp only [g,ContinuousMap.mul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      integral_const_mul] at h
    exact h.symm
  · filter_upwards [mρ] with z hz L ml h
    rw [← hz]
    apply Kernel.ae_ae_of_ae_compProd (p := L)
    rw [Kernel.disintegrate,hρ]
    exact (ae_map_iff mi.aemeasurable ml).mpr h


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : C(X,Y)} {u : Test X} {F : C(Y,E →L[ℝ] ℝ)}
  {b : Pt → Test X} {G : ℕ → Pt → E} {d : ℝ} {D : Kernel (Pt × Y) X}

def FiberSplit (Q : Set Pt) (T : Pt → Measure X) (p : C(X,Y)) (u : Test X)
    (F : C(Y,E →L[ℝ] ℝ)) (b : Pt → Test X) (G : ℕ → Pt → E) (d : ℝ)
    (β : Measure Y) (D : Kernel (Pt × Y) X) :=
  ∀ᵐ z ∂area Q,
    (∀ᵐ a ∂β, ∀ᵐ x ∂D (z,a), p x = a) ∧
    (z ∈ region T u → ∃ g, Tendsto (fun j => G j z) atTop (𝓝 g) ∧
       ∀ᵐ a ∂β, ∀ᵐ x ∂D (z,a), u x = crush (F a g + d * b z x)) ∧
    (z ∉ region T u → ∃ e, ‖e‖ = 1 ∧
       ∀ᵐ a ∂β, F a e ≠ 0 → ∀ᵐ x ∂D (z,a), |u x| = 1)

omit [CompactSpace X] [CompactSpace Y] [Nonempty X]
  [∀ z, IsFiniteMeasure (T z)] [IsFiniteMeasure β] in
theorem Fibered.split (r : Fibered Q p β T D) (s : Split (area Q) T p u F b G d) :
    FiberSplit Q T p u F b G d β D := by
  filter_upwards [r.supp,s] with z hz sz
  refine ⟨hz (fun t => p t.2 = t.1) (measurableSet_eq_fun
    (p.continuous.measurable.comp measurable_snd) measurable_fst)
    (Eventually.of_forall fun _ => rfl),?_,?_⟩
  · intro h
    obtain ⟨g,hg,gg⟩ := sz.1 h
    refine ⟨g,hg,hz (fun t => u t.2 = crush (F t.1 g + d * b z t.2)) ?_ gg⟩
    exact measurableSet_eq_fun (u.continuous.measurable.comp measurable_snd)
      (crush_continuous.comp (((F.continuous.comp continuous_fst).clm_apply continuous_const).add
        (continuous_const.mul ((b z).continuous.comp continuous_snd)))).measurable
  · intro h
    obtain ⟨_,e,he,hh⟩ := sz.2 h
    refine ⟨e,he,?_⟩
    have h0 := hz (fun t => F t.1 e = 0 ∨ |u t.2| = 1)
      ((measurableSet_eq_fun ((F.continuous.comp continuous_fst).clm_apply
        continuous_const).measurable measurable_const).union
        (measurableSet_eq_fun (u.continuous.abs.measurable.comp measurable_snd)
          measurable_const)) (hh.mono fun x hx => or_iff_not_imp_left.mpr hx)
    exact h0.mono fun a ha ne => ha.mono fun _ hx => hx.resolve_left ne

end Mom101.Escape
