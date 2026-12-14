import ApertureNimbusEmpirical101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.OrderCut (Raw)
open Array101.Wave (Strong)
open Array101.Hol (count)
open Burst.Meter (Gauge)
open Rect101.Shift.Cut.Sight (Cloud)
noncomputable section
set_option maxHeartbeats 1000000
variable {A:Ultra} {V L : Type}
open Meridian (Role name)
variable {s : List V} {t : List (Quad V)}
  {x y : V → ℝ} {w : Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ} {i j : Role}

theorem count_le_image {J I : Type} {s : List I} {t : List J} (a : J → I)
    (d : t.Nodup) (sub : ∀ j ∈ t, a j ∈ s)
    (inj : ∀ j ∈ t, ∀ k ∈ t, a j = a k → j = k) (f : I → Prop) :
    count t (fun j => f (a j)) ≤ count s f := by
  classical
  let u := t.filter (fun j => decide (f (a j)))
  let v := s.filter (fun i => decide (f i))
  have sep : (u.map a).Nodup :=
    List.Nodup.map_on (fun j p k q => inj j (List.mem_filter.mp p).1 k (List.mem_filter.mp q).1)
      (d.filter _)
  have small : u.map a ⊆ v := by
    intro i p
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp p
    exact List.mem_filter.mpr ⟨sub j (List.mem_filter.mp h).1, (List.mem_filter.mp h).2⟩
  have l := (sep.subperm small).length_le
  rw [List.length_map] at l
  exact l

theorem empirical_subsample {J I : Type} [MeasurableSpace L] [Nonempty L]
    {s : List I} {t : List J} (a : J → I)
    (d : t.Nodup) (sub : ∀ j ∈ t, a j ∈ s)
    (inj : ∀ j ∈ t, ∀ k ∈ t, a j = a k → j = k)
    (sp : 0 < s.length) (tp : 0 < t.length) (size : s.length ≤ D * t.length)
    (f : I → L) :
    (empirical t (f ∘ a) : Measure L) ≤ (D : ℝ≥0∞) • (empirical s f : Measure L) := by
  refine Measure.le_iff.mpr fun E me => ?_
  let u := count t (fun j => f (a j) ∈ E)
  let v := count s (fun i => f i ∈ E)
  have low : u ≤ v := count_le_image a d sub inj (fun i => f i ∈ E)
  rw [Measure.smul_apply, empirical_apply tp _ me, empirical_apply sp _ me, smul_eq_mul,
    ENNReal.div_le_iff (by exact_mod_cast tp.ne') (ENNReal.natCast_ne_top _),
    ENNReal.div_eq_inv_mul]
  change (u : ℝ≥0∞) ≤ D * ((s.length : ℝ≥0∞)⁻¹ * v) * t.length
  rw [show (D : ℝ≥0∞) * ((s.length : ℝ≥0∞)⁻¹ * v) * t.length =
      (↑s.length : ℝ≥0∞)⁻¹ * (v * D * t.length) by ac_rfl, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast sp.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
  have z : u * s.length ≤ v * D * t.length := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul low size
  exact_mod_cast z

inductive Before : Role → Role → Prop where
  | ab : Before .A .B
  | ac : Before .A .C
  | ad : Before .A .D
  | bc : Before .B .C
  | bd : Before .B .D
  | cd : Before .C .D

theorem Before.edge (h : Before i j) (e : Quad V) :
    (name i e, name j e) ∈ CapAD101.edges e := by cases h <;> simp [CapAD101.edges,name]

theorem Before.sep (h : Before i j) (q : Raw s t x y w R)
    {e f : Quad V} (p : e ∈ t) (z : f ∈ t) : x (name i e) + 1 ≤ x (name j f) := by
  obtain ⟨ab,bc,cd⟩ := q.gp e p f z
  obtain ⟨_,b,c⟩ := q.gp f z f z
  cases h <;> simp only [Net.dots,name] at * <;> linarith

theorem in_sheet (q : Raw s t x y w R) {e : Quad V} (p : e ∈ t)
    (i : Role) : name i e ∈ s := by
  obtain ⟨a,b,c,d⟩ := q.gr.g.vertices _ p
  cases i <;> assumption

theorem pair_subsample [MeasurableSpace L] [Nonempty L] (h : Before i j)
    (q : Raw s t x y w R) (sp : 0 < s.length) (tp : 0 < t.length)
    (size : s.length^2 ≤ D * t.length) (f : V → L) :
    (empirical t (fun e => (f (name i e), f (name j e))) : Measure (L × L)) ≤
      (D : ℝ≥0∞) • (empirical s f : Measure L).prod (empirical s f : Measure L) := by
  rw [empirical_product sp sp]
  refine empirical_subsample (D:=D) (s:=s ×ˢ s) (t:=t)
    (fun e => (name i e, name j e)) q.gr.nd ?_ ?_ ?_ tp ?_ (fun z => (f z.1, f z.2))
  · exact fun _ p => List.mem_product.mpr ⟨in_sheet q p i, in_sheet q p j⟩
  · intro e p b u eq
    refine q.gr.uq e p b u _ (h.edge e) ?_
    rw [eq]; exact h.edge _
  · rw [List.length_product]; exact Nat.mul_pos sp sp
  · rwa [List.length_product,←sq]

end
end Aperture101.Motion.Nimbus
