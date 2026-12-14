import EscapeCanonical101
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

theorem fixed_slope (f : ℝ → Pt) (σ : ℝ → ℝ) (R : ℝ → Pt)
    {p q : ℝ} (d : Pt) (nz : d ≠ 0) (der : HasDerivAt f d p)
    (mono : MonotoneOn σ (Ioo 0 1)) (formula : ∀ u ∈ Ioo (0:ℝ) 1, R (σ u) = f u)
    (p0 : p ∈ Ioo (0:ℝ) 1) (q0 : q ∈ Ioo (0:ℝ) 1)
    (same : σ p = σ q) : ¬ p < q := by
  intro lt
  have flat (u : ℝ) (hu : u ∈ Icc p q) : f u = R (σ p) := by
    have u0 : u ∈ Ioo (0:ℝ) 1 := ⟨p0.1.trans_le hu.1,hu.2.trans_lt q0.2⟩
    rw [←formula u u0, le_antisymm (le_trans (mono u0 q0 hu.2) same.ge) (mono p0 u0 hu.1)]
  have dep := (hasDerivAt_const p (R (σ p))).hasDerivWithinAt.congr flat (formula p p0).symm
  have diff := uniqueDiffOn_Icc lt _ (left_mem_Icc.mpr lt.le)
  exact nz ((der.hasDerivWithinAt.derivWithin diff).symm.trans (dep.derivWithin diff))

theorem sparse_slope
    (nz : ∀ᵐ i ∂L.μ, L.vel i ≠ 0)
    (ch : ∀ᵐ i ∂L.μ, Nonempty (Sight.Chart Φ (L.Γ i)))
    (r : ℝ) : L.μ {i | L.s i.1 i.2 = r} = 0 := by
  obtain ⟨ψ,mψ,v⟩ := L.inverse ch
  have ac : L.μ ≪ law L.ν :=
    (Measure.absolutelyContinuous_of_le L.dom).trans Measure.smul_absolutelyContinuous
  have d := nz.and (v.and (L.line.and (ac.ae_le (L.inside.and L.deriv))))
  obtain ⟨N,sub,mN,nN⟩ := exists_measurable_superset_of_null (ae_iff.mp d)
  let S := {i | (ψ (L.Γ i)).1 = r} ∩ Nᶜ
  have ms : MeasurableSet S :=
    (measurableSet_eq_fun (mψ.fst.comp L.gm) measurable_const).inter mN.compl
  have good (i) (hi : i ∈ S) :
      L.s i.1 i.2 = r ∧ L.vel i ≠ 0 ∧
      (MonotoneOn (L.s i.1) (Ioo 0 1) ∧ ∀ u ∈ Ioo (0:ℝ) 1,
        Φ (move (L.x i.1) (L.y i.1) (L.s i.1 u)) = L.Γ (i.1,u)) ∧
      i.2 ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt (fun t => L.Γ (i.1,t)) (L.vel i) i.2 := by
    have z := not_not.mp (fun k => hi.2 (sub (show i ∈ _ from k)))
    exact ⟨(congrArg Prod.fst z.2.1.symm).trans hi.1,z.1,z.2.2⟩
  have s0 : L.μ S = 0 := by
    apply ac
    apply le_bot_iff.mp
    refine (show law L.ν S ≤ (L.ν.prod (volume : Measure ℝ)) S from Measure.restrict_le_self S).trans ?_
    rw [Measure.prod_apply ms]
    have u (a : Y) : (Prod.mk a ⁻¹' S).Subsingleton := by
      have nlt (b c : ℝ) (hb : (a,b) ∈ S) (hc : (a,c) ∈ S) : ¬ b < c := by
        obtain ⟨rb,nb,⟨mono,line⟩,pb,der⟩ := good (a,b) hb
        obtain ⟨rc,_,_,pc,_⟩ := good (a,c) hc
        exact fixed_slope _ (L.s a) (fun r => Φ (move (L.x a) (L.y a) r)) _
          nb der mono line pb pc (rb.trans rc.symm)
      exact fun b hb c hc => le_antisymm (le_of_not_gt (nlt _ _ hc hb))
        (le_of_not_gt (nlt _ _ hb hc))
    simp [fun a => (u a).measure_zero (volume : Measure ℝ)]
  apply le_bot_iff.mp
  refine (measure_mono_ae ?_).trans s0.le
  have en : ∀ᵐ i ∂L.μ, i ∈ Nᶜ := by simpa [ae_iff] using nN
  filter_upwards [en,v] with i hi e r'
  exact ⟨(congrArg Prod.fst e).trans r',hi⟩

theorem slopes {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (pos : 0 < μ S) {σ : X → ℝ} (free : ∀ r : ℝ, μ {i | σ i = r} = 0) :
    ∃ w : Fin 4 → X, (∀ i, w i ∈ S) ∧ Function.Injective (fun i => σ (w i)) := by
  have n : (σ '' S).Infinite := by
    intro f
    have u := (measure_biUnion_null_iff (s := fun r => {i | σ i = r}) f.countable).mpr
      (fun r _ => free r)
    have b : S ⊆ ⋃ r ∈ σ '' S, {i | σ i = r} := fun i hi =>
      mem_iUnion.mpr ⟨σ i,mem_iUnion.mpr ⟨⟨i,hi,rfl⟩,rfl⟩⟩
    exact pos.not_ge ((measure_mono b).trans u.le)
  let a := n.natEmbedding (σ '' S)
  choose w h e using (fun i : Fin 4 => show ∃ v ∈ S, σ v = (a i.val).val from (a i.val).property)
  refine ⟨w,h,fun i j he => Fin.ext (a.injective (Subtype.ext ?_))⟩
  rw [← e i,← e j]
  exact he
end Mom101.Escape.Jet
