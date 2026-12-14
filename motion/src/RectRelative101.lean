import RectPicture101
namespace Rect101.Shift.Cut.Sight.Cloud.Guides
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {Φ : Pt → Pt} {w o : Pt} (G : Guides Φ w o)

def scale := 2*‖G.M G.k‖
theorem scale_pos : 0<G.scale := by
  have n : G.M G.k ≠ 0 := fun e => G.kn (G.M.injective (e.trans (map_zero _).symm))
  exact mul_pos two_pos (norm_pos_iff.mpr n)

def zoom (r : ℝ) := G.scale⁻¹ * G.height r

theorem canonical (F : Ultrafilter ℝ) (le : (F : Filter ℝ) ≤ 𝓝[>] 0)
    (p : ℝ → Pt) (x : Pt) (t : Trace Φ w F p x) :
    Tendsto (fun r => (G.zoom r)⁻¹ • (p r-o)) (F:Filter ℝ) (𝓝 (G.M x)) := by
  obtain ⟨d,dp,h⟩ := G.scaled F le
  have a := h G.plus _ (Tendsto.mono_left G.go le)
  have b := h G.minus _ (Tendsto.mono_left G.back le)
  have j : d * G.scale = 1 := by
    have eq : ‖d • G.M G.k‖ + ‖d • G.M (-G.k)‖ = 1 := by
      unfold BoundsAt at a b
      apply tendsto_nhds_unique (a.norm.add b.norm)
      apply tendsto_const_nhds.congr'
      filter_upwards [G.positive.filter_mono le] with r hr
      change 1 = ‖(G.height r)⁻¹ • (G.plus r-o)‖ + ‖(G.height r)⁻¹ • (G.minus r-o)‖
      rw [norm_smul,norm_smul,←mul_add,Real.norm_of_nonneg (inv_pos.mpr hr).le]
      exact (inv_mul_cancel₀ hr.ne').symm
    rw [map_neg,smul_neg,norm_neg,norm_smul,Real.norm_of_nonneg dp] at eq
    unfold scale
    linarith
  have u := h p x t
  unfold BoundsAt at u
  have e : G.scale • (d • G.M x) = G.M x := by rw [smul_smul,mul_comm,j,one_smul]
  rw [←e]
  apply (u.const_smul G.scale).congr'
  exact Eventually.of_forall fun r => by
    change G.scale • ((G.height r)⁻¹ • (p r-o)) = (G.zoom r)⁻¹ • (p r-o)
    rw [smul_smul,zoom,mul_inv,inv_inv]

include G in
theorem relative : Nonempty (Chart Φ w) := by
  classical
  refine ⟨o,G.M,G.zoom,(G.positive.mono fun _ p => mul_pos (inv_pos.mpr G.scale_pos) p),
    by unfold zoom; simpa using G.small.const_mul G.scale⁻¹,?_⟩
  intro R ε ep
  apply Filter.mem_iff_ultrafilter.mpr
  intro F le
  change ∀ᶠ r in (F : Filter ℝ), ∀ q,
      ‖Φ q-w‖ ≤ R*r → ‖(G.zoom r)⁻¹ • (q-o) - G.M (r⁻¹ • (Φ q-w))‖ ≤ ε
  by_contra bad
  have e := (not_eventually.mp bad).eventually
  let S (r : ℝ) (q : Pt) := ‖Φ q-w‖ ≤ R*r ∧ ε < ‖(G.zoom r)⁻¹ • (q-o) - G.M (r⁻¹ • (Φ q-w))‖
  have ex : ∀ᶠ r in (F:Filter ℝ), ∃ q, S r q := by
    filter_upwards [e] with r hr
    push Not at hr
    exact hr
  choose p hp using fun r : ℝ => (show ∃ q : Pt, (∃ t,S r t) → S r q from by
    by_cases h : ∃ t,S r t
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨0,fun k => (h k).elim⟩)
  have u := ex.mono (fun r h => hp r h)
  have bd : ∀ᶠ r in (F:Filter ℝ), ‖r⁻¹ • (Φ (p r)-w)‖ ≤ R := by
    have pos : ∀ᶠ r in (F:Filter ℝ),0<r := le self_mem_nhdsWithin
    filter_upwards [u,pos] with r h hr
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_comm]
    exact h.1
  obtain ⟨x,t⟩ := uf_bound bd
  have y := (G.canonical F le p x t).sub (G.M.continuous.continuousAt.tendsto.comp t)
  have z := y.norm.eventually (gt_mem_nhds (show ‖G.M x-G.M x‖<ε by simpa))
  obtain ⟨_,h,g⟩ := (u.and z).exists
  exact (not_lt_of_ge g.le) h.2
end
end Rect101.Shift.Cut.Sight.Cloud.Guides
