import RectAssemble101

namespace Rect101.Shift.Cut
open MeasureTheory Set Filter Topology ProbabilityTheory
noncomputable section

namespace Graph
open Motion

theorem closeness {X : Type} [MetricSpace X] [CompactSpace X] (f : C(X,ℝ))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n (x y : X), Dist.dist x y ≤ b n → |f x - f y| ≤ δ n := by
  let S (n : ℕ) := insert (0:ℝ) {u | ∃ x y : X, Dist.dist x y ≤ b n ∧ u = |f x - f y|}
  have npos (n : ℕ) : 0 ≤ sSup (S n) := by
    apply Real.sSup_nonneg
    rintro u (rfl|⟨x,y,_,rfl⟩)
    · exact le_rfl
    · exact abs_nonneg _
  refine ⟨fun n => sSup (S n),npos,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε e
    obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos e)
    filter_upwards [hb.eventually (gt_mem_nhds hη)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (npos _)]
    refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) (half_lt_self e)
    rintro u (rfl|⟨x,y,d,rfl⟩)
    · exact (half_pos e).le
    · simpa only [Real.dist_eq] using (h (d.trans_lt hn)).le
  · intro n x y d
    refine le_csSup (s := S n) ⟨‖f‖+‖f‖,?_⟩ (Or.inr ⟨x,y,d,rfl⟩)
    rintro u (rfl|⟨v,w,_,rfl⟩)
    · positivity
    · exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm v) (f.norm_coe_le_norm w))

variable {A J X : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
  [MetricSpace J] [MeasurableSpace J] [BorelSpace J] [CompactSpace J] [SecondCountableTopology J]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {P : Fiber A J} {B : ℝ}

def enlarge (F : Motion P B) {L : ℝ} (h : B ≤ L) : Motion P L where
  D := F.D
  V := F.V
  md := F.md
  mv := F.mv
  bd j := (F.bd j).trans h
  bv j := (F.bv j).trans h
  cap := F.cap.trans h
  leaf := F.leaf

/-- At the center z, all continuous test functions on the lifted mark
space work simultaneously. The only angle estimate is about the mark
distance on retained incidences, uniform in the scalar test. -/
theorem leaf_graph (P : Fiber A J) :
    ∀ᵐ z ∂volume, ∀ {B : ℝ} (F : Motion P B),
      Continuous F.D → Continuous F.V → (∀ᵐ j ∂P.β z, F.D j = F.V j) →
      ∀ {o : Pt} {Ω : Set Pt}, MeasurableSet Ω → Ω ⊆ Metric.closedBall o 1 →
      ∀ {r b : ℕ → ℝ} (hr : ∀ n, 0 < r n), Tendsto r atTop (𝓝 0) →
        Tendsto b atTop (𝓝 0) →
      ∀ (G : ℕ → Trace J X) (c : ℕ → A → X) (u v : C(X,ℝ)),
        (∀ n, Measurable (c n)) →
        (∀ n x j, (F.D j).1 = (G n).speed j * u ((G n).angle (x,j))) →
        (∀ n x j, (F.D j).2 = (G n).speed j * v ((G n).angle (x,j))) →
        (∀ n, ∀ᵐ i ∂law P.ν, P.Γ i ∈ Metric.closedBall z (r n) → P.θ i ≠ 0 →
          Dist.dist ((G n).angle ((focus z o r hr n).atX (P.Γ i),P.mark i)) (c n i.1) ≤ b n) →
      ∀ (L : ℝ), B ≤ L → ∀ f : C(X,ℝ), ‖f‖ ≤ L →
      ∃ D : ℕ → Leaf Ω (L*L*P.K),
        Tendsto (fun n => (D n).loss) atTop (𝓝 0) ∧
        Tendsto (fun n => (D n).tips) atTop (𝓝 0) ∧
        (∀ n x, (D n).X x = ∫ j, u j * f j ∂(G n).lawAt P (focus z o r hr n) x) ∧
        (∀ n x, (D n).Y x = ∫ j, v j * f j ∂(G n).lawAt P (focus z o r hr n) x) := by
  filter_upwards [assemble P] with z hz
  intro B F cd cv eq o Ω hs sub r b hr sr sb G c u v mc du dv near L lb f fl
  obtain ⟨δ,hd,sd,bd⟩ := closeness f sb
  let T : ℕ → Score A J L := fun n =>
    ⟨fun p => f ((G n).angle p),fun a => f (c n a),
      f.continuous.measurable.comp (G n).ma,f.continuous.measurable.comp (mc n),
      fun _ => (f.norm_coe_le_norm _).trans fl,fun _ => (f.norm_coe_le_norm _).trans fl⟩
  have h (n : ℕ) : Near P (focus z o r hr n) (T n) (δ n) :=
    (near n).mono fun i hi m t => bd n _ _ (hi m t)
  obtain ⟨D,e,t,x,y⟩ := hz (enlarge F lb) cd cv eq hs sub hr sr hd sd T h
  refine ⟨D,e,t,fun n p => (x n p).trans ?_,fun n p => (y n p).trans ?_⟩
  · exact (G n).project P (focus z o r hr n) p f.continuous.measurable
      u.continuous.measurable (du n p)
  · exact (G n).project P (focus z o r hr n) p f.continuous.measurable
      v.continuous.measurable (dv n p)

end Graph
end
end Rect101.Shift.Cut
