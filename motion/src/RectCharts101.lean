import RectRelative101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

theorem switch_point {i j : A × A} (a : i.1 = j.1) (e : D.point i = D.point j) :
    D.tangent i = D.tangent j := by
  have g : D.cross i = D.cross j := congrArg Prod.fst e
  simp only [tangent,quant,a,g]

variable [SecondCountableTopology A] [CompactSpace A] [Nonempty A]

theorem charts (γ : Measure (Fin 4 → A)) [IsFiniteMeasure γ]
    {C H : ℝ} (cp : 0<C) (hp : 0≤H)
    (pair : ∀ i j : Fin 4, i ≠ j →
      γ.map (fun w => (w i,w j)) ≤ ENNReal.ofReal C • D.ν.prod D.ν)
    (common : ∀ᵐ w ∂γ, ∀ i j : Fin 4, i ≠ j → D.point (w i,w j) = D.point (w 0,w 1))
    (area : γ.map (fun w => D.rank (D.point (w 0,w 1))) ≤ ENNReal.ofReal H • volume) :
    ∀ᵐ z ∂γ.map (fun w => D.rank (D.point (w 0,w 1))), Nonempty (Chart D.rank z) := by
  have mg (i j : Fin 4) : Measurable (fun w : Fin 4 → A => (w i,w j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have ok (i j : Fin 4) (ne : i ≠ j) : ∀ᵐ w ∂γ,
      D.GoodLeaf (w i,w j) ∧ D.x (w i) ≠ D.x (w j) ∧
        wedge (D.tangent (w i,w j)) (D.tangent (w j,w i)) ≠ 0 := by
    have a := (Measure.absolutelyContinuous_of_le (pair i j ne)).trans Measure.smul_absolutelyContinuous
    have r : (γ.map (fun w => (w i,w j))).map (D.rank ∘ D.point) ≤ ENNReal.ofReal H • volume := by
      rw [Measure.map_map (D.mf.comp D.mp) (mg _ _)]
      exact (Measure.map_congr (g := fun w => D.rank (D.point (w 0,w 1)))
        (μ := γ) (f := (D.rank ∘ D.point) ∘ (fun w => (w i,w j)))
        (common.mono fun w e => congrArg D.rank (e i j ne))).le.trans area
    have b := D.transverse _ cp (pair i j ne) hp r
    filter_upwards [ae_of_ae_map (mg _ _).aemeasurable (a.ae_le D.leaves),
      ae_of_ae_map (mg _ _).aemeasurable (a.ae_le D.pair_off),
      ae_of_ae_map (mg _ _).aemeasurable b] with w hw nw tw
    exact ⟨hw,nw,sub_ne_zero.mpr tw⟩
  have g := D.mf.comp (D.mp.comp (mg 0 1))
  apply ae_through g
  have hv := (Measure.absolutelyContinuous_of_le area).trans Measure.smul_absolutelyContinuous
  filter_upwards [common,ae_of_ae_map g.aemeasurable (hv.ae_le D.log_ae),
    ok 0 1 (by decide),ok 1 0 (by decide),ok 2 0 (by decide),ok 0 2 (by decide),
    ok 1 2 (by decide),ok 2 1 (by decide)] with w h hw a b c d e f
  have ua := D.switch_point (i := (w 0,w 2)) (j := (w 0,w 1)) rfl (h 0 2 (by decide))
  have ub := D.switch_point (i := (w 1,w 2)) (j := (w 1,w 0)) rfl
    ((h 1 2 (by decide)).trans (h 1 0 (by decide)).symm)
  have uc := D.switch_point (i := (w 2,w 1)) (j := (w 2,w 0)) rfl
    ((h 2 1 (by decide)).trans (h 2 0 (by decide)).symm)
  exact (D.trio ⟨_,a.1⟩ ⟨_,b.1⟩ ⟨_,c.1⟩ (h 1 0 (by decide)) (h 2 0 (by decide))
    a.2.1 d.2.1 e.2.1 a.2.2 (by simpa only [uc,ub] using f.2.2)
    (by simpa only [ua] using d.2.2) hw).relative
#print axioms charts
end
end Rect101.Shift.Cut.Sight.Cloud
