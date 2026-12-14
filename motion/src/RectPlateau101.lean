import RectImprove101
namespace Rect101.Shift.Cut.Sight
open Set Filter Topology MeasureTheory
noncomputable section
namespace Plateau
variable {X V W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (a : V →ₗ[ℝ] X → W) (f : X → W) (u : ℕ → V)

def locus (s : ℕ → ℕ) : Set X :=
  {x | Tendsto (fun n => a (u (s n)) x) atTop (𝓝 (f x))}

def read (F : Set X) : V →ₗ[ℝ] (F → W) where
  toFun v x := a v x
  map_add' v w := by ext x; simp only [map_add,Pi.add_apply]
  map_smul' c v := by ext x; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem realize (s : ℕ → ℕ) :
    ∃ v : V, ∀ x ∈ locus a f u s, a v x = f x := by
  let b := read a (locus a f u s)
  have t : Tendsto (fun n => b (u (s n))) atTop (𝓝 (fun x => f x.val)) :=
    tendsto_pi_nhds.mpr fun x => x.property
  have r : (fun x => f x.val) ∈ LinearMap.range b :=
    (LinearMap.range b).closed_of_finiteDimensional.mem_of_tendsto t
      (Eventually.of_forall fun n => ⟨_,rfl⟩)
  obtain ⟨v,h⟩ := r
  exact ⟨v,fun x hx => congrFun h ⟨x,hx⟩⟩

/-- Pick a subsequence minimizing the nullity of restriction to its
pointwise convergence locus. Every further limit point against this
target forces the very same interpolant, even on an infinite locus. -/
theorem decisive :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∃ v : V,
      ∀ x, ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
        x ∈ locus a f u (s ∘ t) → a v x = f x := by
  classical
  let K (s) := LinearMap.ker (read a (locus a f u s))
  let p := fun d => ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ d = Module.finrank ℝ (K s)
  have h : ∃ d, p d := ⟨_,id,tendsto_id,rfl⟩
  obtain ⟨s,hs,e⟩ := Nat.find_spec h
  obtain ⟨v,hv⟩ := realize a f u s
  refine ⟨s,hs,v,?_⟩
  intro x t ht hx
  have sub : locus a f u s ⊆ locus a f u (s ∘ t) :=
    fun _ h => Tendsto.comp h ht
  obtain ⟨w,hw⟩ := realize a f u (s ∘ t)
  have d : K (s ∘ t) ≤ K s := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    ext y
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨y,sub y.property⟩
  have rev : Module.finrank ℝ (K s) ≤ Module.finrank ℝ (K (s ∘ t)) :=
    e ▸ Nat.find_min' h ⟨_,hs.comp ht,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le d rev
  have z : v-w ∈ K (s ∘ t) := by
    rw [eq]
    apply LinearMap.mem_ker.mpr
    ext y
    change a (v-w) y = 0
    rw [map_sub,Pi.sub_apply,hv _ y.property,hw _ (sub y.property),sub_self]
  have zg : a (v-w) x = 0 := congrFun (LinearMap.mem_ker.mp z) ⟨x,hx⟩
  rw [map_sub,Pi.sub_apply,hw _ hx] at zg
  exact sub_eq_zero.mp zg

variable [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
/-- No hyperplane-null, a priori coefficient or compactness hypothesis.
If fits in a finite-dimensional family achieve arbitrarily small errors
on sets of mass ≥l, a single fit is exact on mass ≥l. -/
theorem attained {l : ENNReal} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ∀ n, MeasurableSet {x | ‖f x - a (u n) x‖ ≤ δ n})
    (q : ∀ n, l ≤ μ {x | ‖f x - a (u n) x‖ ≤ δ n}) :
    ∃ v : V, l ≤ μ {x | f x = a v x} := by
  obtain ⟨s,hs,v,hv⟩ := decisive a f u
  let H := fun n => {x | ‖f x - a (u (s n)) x‖ ≤ δ (s n)}
  let B := fun n => ⋃ i ≥ n, H i
  have mono : Antitone B := by
    intro n k h
    exact iUnion₂_mono' fun i hi => ⟨i,h.trans hi,Subset.rfl⟩
  have mb (n) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => m _
  have top : l ≤ μ (⋂ n, B n) := by
    rw [mono.measure_iInter (fun n => (mb n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun n => (q (s n)).trans (measure_mono
      (subset_iUnion₂_of_subset n le_rfl (Subset.refl (H n))))
  refine ⟨v,top.trans (measure_mono ?_)⟩
  intro x hx
  have p (n) : ∃ i, n ≤ i ∧ x ∈ H i := by
    obtain ⟨i,hi,mx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
    exact ⟨i,hi,mx⟩
  choose t h1 h2 using p
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono h1 tendsto_id
  apply Eq.symm
  apply hv x t ht
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(hδ.comp (hs.comp ht)).eventually_lt_const he] with n hn
  rw [dist_comm,dist_eq_norm]
  exact (h2 n).trans_lt hn

end Plateau
end
end Rect101.Shift.Cut.Sight
