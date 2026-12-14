import RectBracket101
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
variable {Φ : Pt → Pt} {w o : Pt}

namespace Guides
variable (G : Guides Φ w o) (F : Ultrafilter ℝ) (le : (F : Filter ℝ) ≤ 𝓝[>] 0)

def lens (le : (F : Filter ℝ) ≤ 𝓝[>] 0) : Lens Φ w o where
  F := F
  le := le
  s := fun r => (G.height r)⁻¹
  pos := (G.positive.filter_mono le).mono (fun r hr => inv_pos.mpr hr)
  onto z := by
    obtain ⟨p,t⟩ := G.dense z
    exact ⟨p,Tendsto.mono_left t le⟩

theorem plus_cap : (G.lens F le).Lands G.plus := by
  apply uf_bound (M:=1)
  filter_upwards [G.positive.filter_mono le] with r hr
  change ‖(G.height r)⁻¹ • (G.plus r-o)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
  exact le_add_of_nonneg_right (norm_nonneg _)
theorem minus_cap : (G.lens F le).Lands G.minus := by
  apply uf_bound (M:=1)
  filter_upwards [G.positive.filter_mono le] with r hr
  change ‖(G.height r)⁻¹ • (G.minus r-o)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
  exact le_add_of_nonneg_left (norm_nonneg _)

variable (P : Lens Φ w o)
def _root_.Rect101.Shift.Cut.Sight.Cloud.Lens.Fence (v : Pt) (c r : ℝ) := ∀ t, |c*t|<r → P.Brackets v t

private theorem fence_of {v A B : Pt} {c r : ℝ} (p : P.Caught A) (q : P.Caught B)
    (a : c*wedge v A ≤ -r) (b : r ≤ c*wedge v B) : P.Fence v c r := by
  intro t ht
  obtain ⟨h,g⟩ := abs_lt.mp ht
  have l := a.trans_lt h
  have u := g.trans_le b
  rcases le_total 0 c with d|d
  · exact ⟨⟨A,p,lt_of_mul_lt_mul_left l d⟩,⟨B,q,lt_of_mul_lt_mul_left u d⟩⟩
  exact ⟨⟨B,q,lt_of_not_ge fun e => u.not_ge (mul_le_mul_of_nonpos_left e d)⟩,
    ⟨A,p,lt_of_not_ge fun e => l.not_ge (mul_le_mul_of_nonpos_left e d)⟩⟩

private theorem symmetric {v A : Pt} {c r : ℝ} (p : P.Caught A) (q : P.Caught (-A))
    (e : |c*wedge v A|=r) : P.Fence v c r := by
  have n : c*wedge v (-A) = -(c*wedge v A) := by simp [wedge]; ring
  rcases le_total 0 (c*wedge v A) with h|h
  · rw [abs_of_nonneg h] at e
    exact fence_of P q p (by linarith) e.ge
  rw [abs_of_nonpos h] at e
  exact fence_of P p q (by linarith) (by linarith)

def Width (r : ℝ) := P.Fence G.v G.a r ∧ P.Fence G.u G.b r

private theorem enlarge {r : ℝ} (rp : 0<r) (h : G.Width P r) : G.Width P (2*r) := by
  have pick (a b : ℝ) (ha : |a|<r) (hb : |b|<r) : P.Caught (G.H.symm (a,b)) := by
    obtain ⟨q,t⟩ := P.onto (G.H.symm (a,b))
    refine ⟨q,t,P.trap G.first G.second G.xy t (h.1 _ ?_) (h.2 _ ?_)⟩
    · rwa [← G.hf,G.H.apply_symm_apply]
    rwa [← G.hs,G.H.apply_symm_apply]
  have m := pick (-3*r/4) (-3*r/4) (abs_lt.mpr (by constructor <;> linarith))
    (abs_lt.mpr (by constructor <;> linarith))
  have n := pick (3*r/4) (3*r/4) (abs_lt.mpr (by constructor <;> linarith))
    (abs_lt.mpr (by constructor <;> linarith))
  have z : P.Fence G.k 1 (3*r/2) := by
    apply fence_of P m n <;> rw [←G.hsum,G.H.apply_symm_apply] <;> dsimp only <;> linarith
  have more (a b : ℝ) (lo : |a|<r ∨ |b|<r) (s : |a+b|<3*r/2) :
      P.Caught (G.H.symm (a,b)) := by
    obtain ⟨q,t⟩ := P.onto (G.H.symm (a,b))
    have j := z (wedge G.k (G.H.symm (a,b))) (by
      rw [one_mul,←G.hsum,G.H.apply_symm_apply]; exact s)
    refine ⟨q,t,?_⟩
    rcases lo with a'|b'
    · exact P.trap G.first G.third G.xz t (h.1 _ (by rw [←G.hf,G.H.apply_symm_apply]; exact a')) j
    exact P.trap G.second G.third G.yz t (h.2 _ (by rw [←G.hs,G.H.apply_symm_apply]; exact b')) j
  constructor
  · have i := more (-2*r) (3*r/4) (.inr (abs_lt.mpr (by constructor <;> linarith)))
      (abs_lt.mpr (by constructor <;> linarith))
    have j := more (2*r) (-3*r/4) (.inr (abs_lt.mpr (by constructor <;> linarith)))
      (abs_lt.mpr (by constructor <;> linarith))
    apply fence_of P i j <;> rw [←G.hf,G.H.apply_symm_apply]; dsimp only; linarith
  have i := more (3*r/4) (-2*r) (.inl (abs_lt.mpr (by constructor <;> linarith)))
    (abs_lt.mpr (by constructor <;> linarith))
  have j := more (-3*r/4) (2*r) (.inl (abs_lt.mpr (by constructor <;> linarith)))
    (abs_lt.mpr (by constructor <;> linarith))
  apply fence_of P i j <;> rw [←G.hs,G.H.apply_symm_apply]; dsimp only; linarith

theorem all_land {q : ℝ → Pt} {b : Pt} (t : Trace Φ w F q b) : (G.lens F le).Lands q := by
  let P := G.lens F le
  let r := |(G.H G.k).1|
  have rp : 0<r := abs_pos.mpr G.lead
  have it (n : ℕ) : G.Width P ((2:ℝ)^n*r) := by
    induction n with
    | zero =>
      have a : P.Caught G.k := ⟨G.plus,Tendsto.mono_left G.go le,G.plus_cap F le⟩
      have b : P.Caught (-G.k) := ⟨G.minus,Tendsto.mono_left G.back le,G.minus_cap F le⟩
      rw [pow_zero,one_mul]
      exact ⟨symmetric P a b rfl, symmetric P a b (by rw [←G.hs,G.trail,abs_neg])⟩
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact G.enlarge P (by positivity) ih
  obtain ⟨n,ne⟩ := pow_unbounded_of_one_lt (‖G.H b‖/r) (show (1:ℝ)<2 by norm_num)
  have w := (div_lt_iff₀ rp).mp ne
  refine P.trap G.first G.second G.xy t ((it n).1 _ ?_) ((it n).2 _ ?_)
  · rw [←G.hf]
    exact (show |(G.H b).1| ≤ ‖G.H b‖ by simpa using norm_fst_le (G.H b)).trans_lt w
  rw [←G.hs]
  exact (show |(G.H b).2| ≤ ‖G.H b‖ by simpa using norm_snd_le (G.H b)).trans_lt w
end Guides
end
end Rect101.Shift.Cut.Sight.Cloud
