import EscapeBasis101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {x : Y → ℝ}
  {l : C(Y,D →L[ℝ] ℝ)} {P : Pt →L[ℝ] D}

/-- One small positive conditional sheet; its four roles need only be
dominated by the pooled measure, and a single pair by the pooled product. -/
def Rows (β : Measure Y) (x : Y → ℝ) (l : C(Y,D →L[ℝ] ℝ)) : Prop :=
  ∃ ρ : Measure (Fin 4 → Y), ρ ≠ 0 ∧
    (∀ i, ρ.map (fun a => a i) ≪ β) ∧
    ρ.map (fun a => (a 0,a 1)) ≪ β.prod β ∧
    ∀ᵐ a ∂ρ, Function.Injective (fun i => x (a i)) ∧
      ∀ d : D, ∃ b c : ℝ, ∀ i, l (a i) d = b + x (a i) * c

def Diffuse (β : Measure Y) (l : C(Y,D →L[ℝ] ℝ)) (P : Pt →L[ℝ] D) : Prop :=
  ∀ d : D, (¬ ∃ c : ℝ, d = c • P t) → ∀ r : ℝ, β {y | l y d = r} = 0

theorem cubic {a b c d : ℝ} {y : Fin 4 → ℝ} (inj : Function.Injective y)
    (h : ∀ i, a + y i * (b + y i * (c + y i * d)) = 0) : d = 0 := by
  have pair (i j : Fin 4) (ne : i ≠ j) :
      b + (y i + y j) * c + (y i^2 + y i*y j + y j^2) * d = 0 := by
    apply (mul_eq_zero.mp (show (y i - y j) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (inj.ne ne))
    linear_combination h i - h j
  have three (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      c + (y i + y j + y k) * d = 0 := by
    apply (mul_eq_zero.mp (show (y j - y k) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (inj.ne hjk))
    linear_combination pair i j hij - pair i k hik
  apply (mul_eq_zero.mp (show (y 2 - y 3) * _ = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (inj.ne (by decide)))
  linear_combination three 0 1 2 (by decide) (by decide) (by decide) -
    three 0 1 3 (by decide) (by decide) (by decide)

theorem spread [BorelSpace Y] [IsFiniteMeasure β]
    (ro : Rows β x l) (dif : Diffuse β l P)
    {a b c : D}
    (e : ∀ᵐ y ∂β, l y a + x y * l y b = x y^2 * l y c) :
    ∃ r : ℝ, c = r • P t := by
  obtain ⟨ρ,pos,ac,prod,row⟩ := ro
  have : (ae ρ).NeBot := ae_neBot.mpr pos
  have ev : ∀ᵐ w ∂ρ, ∀ i, l (w i) a + x (w i) * l (w i) b = x (w i)^2 * l (w i) c :=
    ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable ((ac i).ae_le e)
  have ce : ∀ᵐ w ∂ρ, l (w 0) c = l (w 1) c := by
    filter_upwards [ev,row] with w hw h
    obtain ⟨u,v,ha⟩ := h.2 a
    obtain ⟨r,s,hb⟩ := h.2 b
    obtain ⟨p,q,hc⟩ := h.2 c
    have z : -q = 0 := by
      apply cubic (a := u) (b := v+r) (c := s-p) h.1
      intro i
      specialize hw i
      rw [ha i,hb i,hc i] at hw
      linear_combination hw
    rw [neg_eq_zero] at z
    simp only [hc, z,mul_zero]
  by_contra h
  let A := {p : Y × Y | l p.1 c = l p.2 c}
  have m : Measurable (fun y => l y c) :=
    (l.continuous.clm_apply continuous_const).measurable
  have mA : MeasurableSet A :=
    measurableSet_eq_fun (m.comp measurable_fst) (m.comp measurable_snd)
  have z : (β.prod β) A = 0 := by
    rw [Measure.prod_apply mA]
    have vz (v : Y) : β (Prod.mk v ⁻¹' A) = 0 := by
      convert dif c h (l v c) using 2
      exact Set.ext fun y => eq_comm
    simp [vz]
  have pz := prod z
  rw [Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) mA] at pz
  have dne : ∀ᵐ w ∂ρ, l (w 0) c ≠ l (w 1) c := by
    rw [ae_iff]
    simpa [A] using pz
  obtain ⟨w,h₁,h₂⟩ := (ce.and dne).exists
  exact h₂ h₁
end Mom101.Escape.Jet
