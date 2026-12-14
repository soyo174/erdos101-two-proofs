import EscapeFull101
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift
noncomputable section
namespace Mom101.Escape

open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] {S Ω Q : Set Pt} {v : I → Pt} {w : J → Pt}

def Cross (a b : Pt) := a.1 * b.2 - a.2 * b.1 ≠ 0

def Rays (Ω S : Set Pt) (v : I → Pt) :=
  ∀ x ∈ S, ∃ i, ∀ᵐ t : ℝ ∂volume, x + t • v i ∈ Ω → x + t • v i ∈ S

def Along (Ω S : Set Pt) (u x : Pt) :=
  ∀ t : ℝ, x + t • u ∈ Ω → x + t • u ∈ closure S

theorem along_closed (h : IsOpen Ω) (u : Pt) :
    IsClosed {x | Along Ω S u x} := by
  unfold Along
  rw [ofPred_forall]
  apply isClosed_iInter
  intro i
  let f (x : Pt) := x + i • u
  have c : Continuous f := continuous_id.add continuous_const
  rw [show {x : Pt | x + i • u ∈ Ω → x + i • u ∈ closure S} =
      (f ⁻¹' Ω)ᶜ ∪ (f ⁻¹' closure S) by
        ext; simp only [mem_ofPred_eq,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or,f]]
  exact (h.preimage c).isClosed_compl.union (isClosed_closure.preimage c)

theorem Rays.along (h : IsOpen Ω) (r : Rays Ω S v) {z : Pt} (hz : z ∈ closure S) :
    ∃ i, Along Ω S (v i) z := by
  suffices closure S ⊆ ⋃ i, {x | Along Ω S (v i) x} from mem_iUnion.mp (this hz)
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i => along_closed h _)
  intro x hx
  obtain ⟨i,hi⟩ := r x hx
  refine mem_iUnion.mpr ⟨i,?_⟩
  intro t ht
  by_contra hn
  let f (s : ℝ) := x + s • v i
  have hf : Continuous f := by unfold f; fun_prop
  have pos := ((h.inter isClosed_closure.isOpen_compl).preimage hf).measure_pos
    volume (show (f ⁻¹' (Ω ∩ (closure S)ᶜ)).Nonempty from ⟨t,ht,hn⟩)
  refine pos.ne' (measure_mono_null ?_ (ae_iff.mp hi))
  intro s hs bad
  exact hs.2 (subset_closure (bad hs.1))

def cost (y x : Pt) := (x.1-y.1)^2 + (x.2-y.2)^2

theorem along_min (h : IsOpen Ω) {u x y : Pt} (hx : x ∈ Ω)
    (r : Along Ω S u x) (m : IsMinOn (cost y) (closure S) x) :
    (x.1-y.1)*u.1 + (x.2-y.2)*u.2 = 0 := by
  let g (t : ℝ) := cost y (x + t • u)
  have gm : IsLocalMin g 0 := by
    have ae := ((line (z := x) (v := u) 0).continuousAt.tendsto.eventually
      (h.eventually_mem (show x + (0:ℝ) • u ∈ Ω from by simpa using hx)))
    apply ae.mono
    intro t ht
    change cost y (x + (0:ℝ) • u) ≤ cost y (x + t • u)
    simpa using isMinOn_iff.mp m _ (r _ ht)
  have g1 := ((((hasDerivAt_id' (0:ℝ)).mul_const u.1).const_add x.1).sub_const y.1).pow 2
  have g2 := ((((hasDerivAt_id' (0:ℝ)).mul_const u.2).const_add x.2).sub_const y.2).pow 2
  have e := gm.hasDerivAt_eq_zero (g1.add g2)
  norm_num at e
  linarith


theorem zero_of_ortho {a b x y : Pt} (h : Cross a b)
    (r : (x.1-y.1)*a.1 + (x.2-y.2)*a.2 = 0)
    (s : (x.1-y.1)*b.1 + (x.2-y.2)*b.2 = 0) : x = y := by
  apply Prod.ext
  · exact sub_eq_zero.mp (mul_eq_zero.mp
      (show (x.1-y.1)*(a.1*b.2-a.2*b.1) = 0 by
        linear_combination b.2 * r - a.2 * s) |>.resolve_right h)
  · exact sub_eq_zero.mp (mul_eq_zero.mp
      (show (x.2-y.2)*(a.1*b.2-a.2*b.1) = 0 by
        linear_combination a.1 * s - b.1 * r) |>.resolve_right h)

theorem cost_lo (x y : Pt) : dist x y ^ 2 ≤ cost y x := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,cost]
  rcases le_total |x.1-y.1| |x.2-y.2| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem cost_hi (x y : Pt) : cost y x ≤ 2 * dist x y ^ 2 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,cost,two_mul]
  apply add_le_add
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

theorem Rays.dense (op : IsOpen Ω) (conn : IsPreconnected Ω) (cp : IsCompact (closure S))
    (h : ∀ i j, Cross (v i) (w j)) (r : Rays Ω S v) (s : Rays Ω S w)
    (non : (Ω ∩ S).Nonempty) : Ω ⊆ closure S := by
  have step (x : Pt) (hx : x ∈ Ω) (x0 : x ∈ closure S) : x ∈ interior (closure S) := by
    obtain ⟨b,hb,hx'⟩ := Metric.isOpen_iff.mp op x hx
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (ball_mem_nhds x (show 0 < b/4 by linarith))
    intro y hy
    have dxy : dist x y < b/4 := by rwa [dist_comm,← mem_ball]
    obtain ⟨z,hz,m⟩ := cp.exists_isMinOn ⟨x,x0⟩ (f := cost y) (by unfold cost; fun_prop)
    have dzy : dist z y ≤ 2 * dist x y := by
      have m' := (cost_lo z y).trans ((isMinOn_iff.mp m x x0).trans (cost_hi x y))
      nlinarith [show 0 ≤ dist z y from dist_nonneg, show 0 ≤ dist x y from dist_nonneg]
    have zi : z ∈ Ω := hx' (by
      rw [mem_ball]
      have := dist_triangle z y x
      rw [dist_comm y] at this
      linarith)
    obtain ⟨i,hi⟩ := r.along op hz
    obtain ⟨j,hj⟩ := s.along op hz
    exact (zero_of_ortho (h i j) (along_min op zi hi m) (along_min op zi hj m)) ▸ hz
  have un : Ω ⊆ interior (closure S) ∪ (closure S)ᶜ := by
    intro x hx
    by_cases h0 : x ∈ closure S
    · exact Or.inl (step x hx h0)
    exact Or.inr h0
  rcases conn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr (fun _ h1 h2 => h2 (interior_subset h1))) un with e|e
  · exact e.trans interior_subset
  · obtain ⟨x,hx,hx'⟩ := non
    exact False.elim (e hx (subset_closure hx'))

end Mom101.Escape
