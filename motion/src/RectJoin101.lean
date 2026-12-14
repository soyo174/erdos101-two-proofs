import RectFrame101
import EscapeFull101
namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section
namespace Sight

open Motion Graph Mom101 Mom101.Escape
namespace Physical
variable {A J : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MetricSpace J] [MeasurableSpace J] [BorelSpace J] [CompactSpace J]
  [SecondCountableTopology A] [SecondCountableTopology J] [Nonempty A]
  {P : Fiber A J} {Φ : Pt → Pt} {z o : Pt} {r : ℕ → ℝ}
  (E : Physical P Φ) {C : Chart Φ z}

omit [Nonempty A] [CompactSpace A] [CompactSpace J]
    [SecondCountableTopology J] [SecondCountableTopology A] in
theorem kernel_meas (R : Redraw A C r) (o : Pt) (hr : ∀ n,0 < r n) (n : ℕ) :
    Measurable (E.kernel R o hr n) := by
  let D := E.lift R o n
  let Z := focus z o r hr n
  let f : Pt × J → ENNReal := fun p => ENNReal.ofReal (D.speed p.2)
  have mf : Measurable f := (D.ms.comp measurable_snd).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun S ms => ?_
  have a : Measurable ((D.angle ⁻¹' S).indicator f) := mf.indicator (D.ma ms)
  have b := a.lintegral_kernel_prod_right' (κ:=P.β.comap Z.atW Z.mw)
  convert b using 1
  symm
  funext x
  change (∫⁻ j, (D.angle ⁻¹' S).indicator f (x,j) ∂P.β (Z.atW x)) = D.lawAt P Z x S
  let g := fun j => D.angle (x,j)
  have mg : Measurable g := D.ma.comp measurable_prodMk_left
  rw [Trace.lawAt,Measure.map_apply mg ms,withDensity_apply _ (mg ms),←lintegral_indicator (mg ms)]
  refine lintegral_congr fun j => ?_
  by_cases h : D.angle (x,j) ∈ S <;> simp [f,g,h]

def angle : C(A × I,ℝ) := ⟨fun x => x.2.val, continuous_subtype_val.comp continuous_snd⟩

def amount (D : A → ℝ) (hd : Continuous D) (C : Chart Φ z) (o x : Pt) : C(A × I,ℝ) :=
  ⟨fun i => D i.1 * (C.M (x-o)).1, (hd.comp continuous_fst).mul continuous_const⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ProperSpace W] [MeasurableSpace W] [BorelSpace W]

theorem strips :
    ∀ᵐ z ∂volume, ∀ (C : Chart Φ z) {o : Pt} {Ω Q : Set Pt} {w h : ℝ},
      0 ≤ w → 0 ≤ h → IsOpen Ω → rect w h ⊆ Ω → Ω ⊆ Metric.closedBall o 1 →
      Convex ℝ Q → IsCompact Q → Q ⊆ interior (rect w h) →
      (∀ᵐ x ∂Mom101.area Q, x ∈ interior Q) → (interior Q)ᶜ.Nonempty →
      (∀ t : ℝ, E.base z {i | E.x i = t} = 0) →
      ∀ {r : ℕ → ℝ} (hr : ∀ n, 0 < r n), Tendsto r atTop (𝓝 0) →
      ∀ (R : Redraw A C r) (cu : Continuous R.U),
      (∀ n, ∀ᵐ i ∂law P.ν, P.θ i ≠ 0 → R.valid P n i) →
      ∀ (F : C(A,W →L[ℝ] ℝ)) (G : ℕ → Pt → W) {c : ℕ → ℝ} {d : ℝ},
      Spans (E.base z) F →
      (∀ n a, C.h (r n) * R.U a / R.H n = c n * R.U a) →
      (∀ n, ∀ᵐ x ∂Mom101.area Q, ∀ a, R.raw n (a,z + r n • (x-o)) / R.H n = F a (G n x)) →
      Tendsto c atTop (𝓝 d) → ∀ {l : ENNReal} {D : ℝ},
      (∀ n, Measurable (G n)) → (∀ n, l ≤ Mom101.area Q {x | ‖G n x‖ ≤ D}) →
      ∃ T : Pt → Measure (A × I), (∀ z, IsFiniteMeasure (T z)) ∧ Measurable T ∧
      (∀ z, (T z).real univ ≤ E.B * P.K) ∧ (∀ᵐ t ∂Mom101.area Q, (T t).map Prod.fst = E.base z) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ f : Test (A × I), Tendsto (fun j => ∫ t in Q,
        (obs (E.kernel R o hr (s j)) f t - obs T f t)^2) atTop (𝓝 0)) ∧
      (∀ᵐ t ∂Mom101.area Q, ∀ f : Test (A × I), Tendsto (fun j => obs (E.kernel R o hr (s j)) f t)
        atTop (𝓝 (obs T f t))) ∧
      MeasurableSet (region T angle) ∧ l ≤ Mom101.area Q (region T angle) ∧
      Split (Mom101.area Q) T ContinuousMap.fst angle F (amount R.U cu C o) (G ∘ s) d ∧
      ∃ D : Kernel (Pt × A) (A × I), IsMarkovKernel D ∧ Fibered Q ContinuousMap.fst (E.base z) T D ∧
        FiberSplit Q T ContinuousMap.fst angle F (amount R.U cu C o) (G ∘ s) d (E.base z) D ∧
          Strips Q (fun a => (E.ux C a,E.vy C a)) (E.base z) D := by
  filter_upwards [E.represented,E.bound_base,E.marginal] with z rep b mar
  intro C o Ω Q w h hw hh op ins small cv cq sub full nq dif r hr sr R cu val F G c d sp sc e hc l D mg size
  have sb := sub.trans (interior_subset.trans (ins.trans small))
  have : Nonempty (A × I) := ⟨Classical.arbitrary A,0,by constructor <;> norm_num⟩
  refine extract_strips (E.frame C) ContinuousMap.fst E.x (E.ux C) (E.vy C)
    (E.base z) rfl rfl (E.transverse C) dif hw hh op ins cv cq sub full nq
    (E.kernel_meas R o hr) ?_ b (mar cq.measurableSet sb hr sr R)
    (rep C op.measurableSet small hr sr R val Q) F angle (amount R.U cu C o)
    G sp ?_ hc mg size
  · intro j
    filter_upwards [ae_restrict_of_ae ((focus z o r hr j).qmw.ae E.bound_base)] with x hx
    have a := E.read_label (o:=o) R hr j x 1
    simp only [ContinuousMap.one_apply,integral_const,smul_eq_mul,mul_one] at a
    exact a.le.trans hx
  · intro n
    filter_upwards [e n] with x gx
    unfold On kernel Trace.lawAt
    refine (ae_map_iff ((E.lift R o n).ma.comp measurable_prodMk_left).aemeasurable
      (measurableSet_eq_fun angle.continuous.measurable
        (crush_continuous.comp (((F.continuous.comp continuous_fst).clm_apply continuous_const).add
          (continuous_const.mul (amount R.U cu C o x).continuous))).measurable)).mpr ?_
    refine ae_of_all _ fun j => ?_
    let a := E.label j
    change crush ((R.raw n (a,z+r n • (x-o)) + C.h (r n)*R.U a*(C.M (x-o)).1)/R.H n) =
      crush (F a (G n x) + c n * (R.U a * (C.M (x-o)).1))
    rw [add_div,gx,mul_div_right_comm,sc,mul_assoc]
end Physical
end Sight
end
end Rect101.Shift.Cut
