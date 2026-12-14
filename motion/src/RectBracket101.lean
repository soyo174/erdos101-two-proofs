import RectGuides101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

variable {Φ : Pt → Pt} {w o : Pt} {x y : ℝ} {v u : Pt} {L : Filter ℝ}
  {p q : ℝ → Pt} {a b A B : Pt} {s : ℝ → ℝ}

def BoundsAt (o : Pt) (s : ℝ → ℝ) (L : Filter ℝ) (q : ℝ → Pt) (A : Pt) : Prop :=
  Tendsto (fun r => s r • (q r-o)) L (𝓝 A)

theorem Compares.lim [L.NeBot] (c : Compares Φ w x v) (le : L ≤ 𝓝[>] 0)
    (ps : ∀ᶠ r in L, 0 < s r)
    (ta : Trace Φ w L p a) (tb : Trace Φ w L q b)
    (ha : BoundsAt o s L p A) (hb : BoundsAt o s L q B) (lt : wedge v a < wedge v b) :
    test x A ≤ test x B := by
  obtain ⟨f,hf,he⟩ := c le ta tb lt
  have lim {g : ℝ → Pt} {z : Pt} (h : BoundsAt o s L g z) :
      Tendsto (fun r => test (f r) (s r • (g r-o))) L (𝓝 (test x z)) :=
    (h.fst_nhds.mul hf).add h.snd_nhds
  apply le_of_tendsto_of_tendsto (lim ha) (lim hb)
  filter_upwards [ps,he] with r hr h
  change 0 ≤ ((q r).1-(p r).1)*f r+((q r).2-(p r).2) at h
  change s r*((p r).1-o.1)*f r+s r*((p r).2-o.2) ≤
    s r*((q r).1-o.1)*f r+s r*((q r).2-o.2)
  linarith [mul_nonneg hr.le h]

theorem test_unique {x y : ℝ} (e : x ≠ y) {p q : Pt}
    (l : test x p = test x q) (m : test y p = test y q) : p = q := by
  unfold test at l m
  have a := (mul_eq_zero.mp (show (x-y)*(p.1-q.1) = 0 by linarith)).resolve_left (sub_ne_zero.mpr e)
  exact Prod.ext (sub_eq_zero.mp a) (by rw [sub_eq_zero.mp a] at l; linarith)

theorem uf_bound {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {F : Ultrafilter ℝ} {f : ℝ → E} {M : ℝ} (h : ∀ᶠ r in (F : Filter ℝ), ‖f r‖ ≤ M) :
    ∃ z, Tendsto f (F : Filter ℝ) (𝓝 z) := by
  have l : (F.map f : Filter E) ≤ 𝓟 (Metric.closedBall (0:E) M) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact h.mono (fun r hr => by simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right])
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ l
  exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩

structure Lens (Φ : Pt → Pt) (w o : Pt) where
  F : Ultrafilter ℝ
  le : (F : Filter ℝ) ≤ 𝓝[>] 0
  s : ℝ → ℝ
  pos : ∀ᶠ r in (F : Filter ℝ), 0 < s r
  onto : ∀ z, ∃ q, Trace Φ w F q z

namespace Lens
variable (P : Lens Φ w o)

def Lands (q : ℝ → Pt) : Prop := ∃ z, BoundsAt o P.s P.F q z
def Caught (z : Pt) : Prop := ∃ q, Trace Φ w P.F q z ∧ P.Lands q
def Brackets (v : Pt) (t : ℝ) : Prop :=
  (∃ a, P.Caught a ∧ wedge v a < t) ∧ (∃ b, P.Caught b ∧ t < wedge v b)

theorem zero_trap (c : Compares Φ w x v) (tq : Trace Φ w P.F q b)
    (br : P.Brackets v (wedge v b)) {d : ℝ → ℝ}
    (dp : ∀ᶠ r in (P.F : Filter ℝ), 0 < d r)
    (dl : Tendsto d P.F (𝓝 0)) (h : BoundsAt o (fun r => d r * P.s r) P.F q B) :
    test x B = 0 := by
  obtain ⟨⟨a,⟨g,tg,G,hg⟩,l⟩,⟨a',⟨f,tf,H,hf⟩,u⟩⟩ := br
  have pos := (dp.and P.pos).mono (fun _ he => mul_pos he.1 he.2)
  have aux {p : ℝ → Pt} {A : Pt} (hp : BoundsAt o P.s P.F p A) :
      BoundsAt o (fun r => d r * P.s r) P.F p 0 := by
    unfold BoundsAt at hp ⊢
    simpa only [smul_smul,zero_smul] using dl.smul hp
  exact le_antisymm (by simpa [test] using c.lim P.le pos tq tf h (aux hf) u)
    (by simpa [test] using c.lim P.le pos tg tq (aux hg) h l)

theorem trap (c : Compares Φ w x v) (e : Compares Φ w y u) (ne : x ≠ y)
    (tq : Trace Φ w P.F q b) (bv : P.Brackets v (wedge v b))
    (bu : P.Brackets u (wedge u b)) : P.Lands q := by
  let Y (r : ℝ) := P.s r • (q r - o)
  let d (r : ℝ) := (1 + ‖Y r‖)⁻¹
  have dp (r) : 0 < d r := by unfold d; positivity
  have add (r) : ‖d r • Y r‖ + d r = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (dp r).le]
    unfold d
    field_simp
    ring
  obtain ⟨D,td⟩ := uf_bound (F := P.F) (f := d) (M := 1)
    (Eventually.of_forall (fun r => by rw [Real.norm_of_nonneg (dp r).le]; linarith [add r,norm_nonneg (d r • Y r)]))
  obtain ⟨z,tz⟩ := uf_bound (F := P.F) (f := fun r => d r • Y r) (M := 1)
    (Eventually.of_forall (fun r => by linarith [add r,dp r]))
  have nd : D ≠ 0 := by
    intro hd
    subst D
    have ht : BoundsAt o (fun r => d r * P.s r) P.F q z := by
      simpa only [Y,smul_smul,BoundsAt] using tz
    have hv := P.zero_trap c tq bv (Eventually.of_forall dp) td ht
    have hu := P.zero_trap e tq bu (Eventually.of_forall dp) td ht
    have hz : z = 0 := test_unique ne (by simpa [test] using hv) (by simpa [test] using hu)
    have h : ‖z‖ + 0 = 1 := tendsto_nhds_unique (tz.norm.add td)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun r => (add r).symm)))
    simp [hz] at h
  refine ⟨D⁻¹ • z,?_⟩
  exact ((td.inv₀ nd).smul tz).congr'
    (Eventually.of_forall (fun r => inv_smul_smul₀ (dp r).ne' _))

end Lens

end
end Rect101.Shift.Cut.Sight.Cloud
