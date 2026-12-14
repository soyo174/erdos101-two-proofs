import RectTicket101
import Mathlib.MeasureTheory.Measure.Regular
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Function
noncomputable section

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]

theorem rectangle_tests {X : Type} [MeasurableSpace X] (θ : Measure X)
    (μ ν : X → Measure (A × A)) [∀ z, IsFiniteMeasure (ν z)]
    (h : ∀ S T : Set A, MeasurableSet S → MeasurableSet T →
      ∀ᵐ z ∂θ, μ z (S ×ˢ T) ≤ ν z (S ×ˢ T)) : ∀ᵐ z ∂θ, μ z ≤ ν z := by
  classical
  cases isEmpty_or_nonempty A with
  | inl no =>
    exact ae_of_all _ (fun _ => Measure.le_iff.mpr (fun s _ => by rw [Set.eq_empty_of_isEmpty s]; simp))
  | inr yes =>
    let r (k : ℕ) := 1/((k:ℝ)+1)
    let ball := fun k n => Metric.ball (denseSeq A n) (r k)
    let cell k n := disjointed (ball k) n
    have ms (k n : ℕ) : MeasurableSet (cell k n) :=
      MeasurableSet.disjointed (show ∀ i, MeasurableSet (ball k i) from fun _ => measurableSet_ball) n
    have all (k : ℕ) (a : A) : ∃ n, a ∈ cell k n := by
      apply mem_iUnion.mp
      unfold cell
      rw [iUnion_disjointed]
      obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq A) a (r k) (show 0<r k by unfold r;positivity)
      exact mem_iUnion.mpr ⟨n,Metric.mem_ball.mpr hn⟩
    have small (k n : ℕ) {a b : A} (ha : a ∈ cell k n) (hb : b ∈ cell k n) :
        Dist.dist b a < r k + r k := by
      have i : a ∈ ball k n := disjointed_subset (ball k) n ha
      have j : b ∈ ball k n := disjointed_subset (ball k) n hb
      exact (dist_triangle_right _ _ (denseSeq A n)).trans_lt
        (add_lt_add (Metric.mem_ball.mp j) (Metric.mem_ball.mp i))
    have e : ∀ᵐ z ∂θ, ∀ k : ℕ, ∀ i : ℕ × ℕ,
        μ z (cell k i.1 ×ˢ cell k i.2) ≤ ν z (cell k i.1 ×ˢ cell k i.2) :=
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => h _ _ (ms k i.1) (ms k i.2)
    filter_upwards [e] with z hz
    apply Measure.le_iff.mpr
    intro F _
    rw [F.measure_eq_iInf_isOpen (ν z)]
    refine le_iInf fun U => le_iInf fun sub => le_iInf fun op => (measure_mono sub).trans ?_
    let tile (k : ℕ) (i : ℕ × ℕ) := cell k i.1 ×ˢ cell k i.2
    let deck (k : ℕ) (i : ℕ × ℕ) := if tile k i ⊆ U then tile k i else ∅
    let board (k : ℕ) := ⋃ i, deck k i
    have ba (k : ℕ) : μ z (board k) ≤ ν z U := by
      have su : board k ⊆ U := iUnion_subset fun i => by unfold deck; split; assumption; exact empty_subset _
      have dj : Pairwise (Disjoint on deck k) := by
        intro i j ne
        change Disjoint (deck k i) (deck k j)
        unfold deck
        split <;> split <;> try simp only [disjoint_empty,empty_disjoint]
        rw [Set.disjoint_left]
        intro a v w
        apply ne
        ext
        · exact by_contradiction fun u => (Set.disjoint_left.mp
            (disjoint_disjointed (ball k) (show i.1 ≠ j.1 from u))) v.1 w.1
        exact by_contradiction fun u => (Set.disjoint_left.mp
          (disjoint_disjointed (ball k) (show i.2 ≠ j.2 from u))) v.2 w.2
      have me (i) : MeasurableSet (deck k i) := by
        unfold deck; split
        · exact (ms k i.1).prod (ms k i.2)
        exact MeasurableSet.empty
      apply le_trans _ (measure_mono su)
      unfold board
      rw [measure_iUnion dj me,measure_iUnion dj me]
      apply ENNReal.tsum_le_tsum
      intro i
      unfold deck
      split
      · exact hz k i
      simp
    let L (k : ℕ) := ⋂ n ≥ k, board n
    have mono : Monotone L := fun _ _ h => iInter₂_mono' fun n hn => ⟨n,h.trans hn,Subset.rfl⟩
    have inside : U ⊆ ⋃ k, L k := by
      intro a ha
      obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp op a ha
      have tr : Tendsto r atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨k,hk⟩ := eventually_atTop.1
        ((tr.add tr).eventually (gt_mem_nhds (show (0:ℝ)+0<ε by simpa)))
      apply mem_iUnion.mpr
      refine ⟨k,mem_iInter₂.mpr (fun n hn => ?_)⟩
      obtain ⟨i,hi⟩ := all n a.1
      obtain ⟨j,hj⟩ := all n a.2
      have w : tile n (i,j) ⊆ U := by
        intro b hb
        apply sub
        rw [Metric.mem_ball,Prod.dist_eq]
        exact (max_lt (small n i hi hb.1) (small n j hj hb.2)).trans (hk n hn)
      refine mem_iUnion.mpr ⟨(i,j),?_⟩
      rw [show deck n (i,j) = tile n (i,j) from if_pos w]
      exact ⟨hi,hj⟩
    refine (measure_mono inside).trans ?_
    rw [mono.measure_iUnion]
    exact iSup_le fun k => (measure_mono (show L k ⊆ board k from
      fun _ h => mem_iInter₂.mp h k le_rfl)).trans (ba k)

variable [CompactSpace A] [Nonempty A] (D : Cloud A)
    (γ : Measure (Fin 4 → A)) [IsFiniteMeasure γ]
    (ρ : Kernel Pt (Fin 4 → A)) [IsFiniteKernel ρ]
    (h : volume ⊗ₘ ρ = γ.map (fun w => (D.rank (D.point (w 0,w 1)),w)))
    {C : ℝ} (hC : 0<C)
    (pair : γ.map (fun w => (w 0,w 1)) ≤ ENNReal.ofReal C • D.ν.prod D.ν)

include h hC pair in
theorem conditional :
    ∀ᵐ z ∂volume, ∃ σ : Measure A, IsFiniteMeasure σ ∧
       (ρ z).map (fun w => (w 0,w 1)) ≪ σ.prod σ := by
  let κ := D.passage.condKernel
  have ke := D.passage.disintegrate κ
  let F := fun z => ENNReal.ofReal (C * ((D.passage.fst.rnDeriv volume z).toReal *
      unitArea * ((D.K:ℝ)+1)^2)^2 / unitArea)
  let ν := fun z => F z • (κ z).prod (κ z)
  have fin (z : Pt) : IsFiniteMeasure (ν z) := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let g := fun w : Fin 4 → A => (w 0,w 1)
  have mg : Measurable g := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  suffices ok : ∀ᵐ z ∂volume, (ρ z).map g ≤ ν z by
    filter_upwards [ok] with z hz
    exact ⟨κ z,inferInstance,(Measure.absolutelyContinuous_of_le hz).trans Measure.smul_absolutelyContinuous⟩
  apply rectangle_tests volume
  intro S T hs ht
  have ft : IsFiniteMeasure (volume ⊗ₘ ρ) := by rw [h]; infer_instance
  have f := kernel_density volume ρ (mg (hs.prod ht)) one_pos
  have lp : 0 < (D.K:ℝ)+1 := by positivity
  have a := kernel_density D.passage.fst κ hs lp
  have b := kernel_density D.passage.fst κ ht lp
  filter_upwards [f,a,b,Measure.rnDeriv_self (volume : Measure Pt)] with z f' a' b' eq
  simp only [one_pow,one_mul,eq,ENNReal.toReal_one,mul_one] at f'
  rw [ke] at a' b'
  have u := le_of_tendsto_of_tendsto f' ((a'.const_mul C).mul b') (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    exact D.raw_capture γ ρ h hC pair hs ht z hr.1 hr.2.le)
  unfold ν F
  rw [Measure.map_apply mg (hs.prod ht),Measure.smul_apply,smul_eq_mul,Measure.prod_prod]
  have c := unitArea_pos
  rw [← ENNReal.ofReal_toReal (measure_ne_top (ρ z) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (κ z) S),
    ← ENNReal.ofReal_toReal (measure_ne_top (κ z) T),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ c]
  simp only [Measure.real] at u
  linarith only [u]
end
end Rect101.Shift.Cut.Sight.Cloud
