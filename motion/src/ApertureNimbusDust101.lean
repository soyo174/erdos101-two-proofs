import ApertureNimbusTwins101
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
open ProbabilityTheory
open Burst.Meter (Cards)
variable {Q : Type} {J : Type}
variable [MeasurableSpace L] [MeasurableSpace Q] [Nonempty L]
  {f : V → L} {c : List (Quad V)} {cs : List (List (Quad V))}
  {qs : List (Quad V) → Q}

theorem count_cross (s : List V) (t : List J) (p : V → Prop) (q : J → Prop) :
    count (s ×ˢ t) (fun u => p u.1 ∧ q u.2) = count s p * count t q := by
  classical
  induction s with
  | nil => simp [count]
  | cons a s ih =>
    rw [List.product_cons]
    by_cases e : p a
    · simp [count,List.filter_map,Function.comp_def,e,Nat.add_mul,add_comm] at ih ⊢
      exact ih
    simp [count,List.filter_map,Function.comp_def,e] at ih ⊢
    exact ih

theorem count_every (s : List V) : count s (fun _ => True) = s.length := by simp [count]

theorem count_first (s : List V) (t : List J) (p : V → Prop) :
    count (s ×ˢ t) (fun u => p u.1) = count s p * t.length := by
  simpa only [and_true,count_every] using count_cross s t p (fun _ => True)

theorem count_second (s : List V) (t : List J) (p : J → Prop) :
    count (s ×ˢ t) (fun u => p u.2) = s.length * count t p := by
  simpa only [true_and,count_every] using count_cross s t (fun _ => True) p

omit [Nonempty L] in
theorem front_meas : Measurable (front (L:=L) (Q:=Q)) := measurable_fst.comp measurable_snd
omit [Nonempty L] in
theorem back_meas : Measurable (back (L:=L) (Q:=Q)) := measurable_snd.comp measurable_snd
omit [Nonempty L] in
theorem tag_meas : Measurable (tag (L:=L) (Q:=Q)) := (measurable_pi_apply 0).comp front_meas
omit [Nonempty L] in
theorem mate_meas : Measurable (mate (L:=L) (Q:=Q)) := (measurable_pi_apply 0).comp back_meas
omit [Nonempty L] in
theorem pair_meas : Measurable (pair (L:=L) (Q:=Q)) := tag_meas.prodMk mate_meas
omit [Nonempty L] in
theorem home_meas : Measurable (home (L:=L) (Q:=Q)) := measurable_fst

theorem dust_front (f : V → L) (qs : List (Quad V) → Q) (c : List (Quad V))
    {E : Set (Row L)} (me : MeasurableSet E) :
    dust f qs c (front ⁻¹' E) = count c (fun i => quartet f i ∈ E) := by
  rw [dust_apply f qs c (front_meas me)]
  change (count (c ×ˢ c) (fun u => quartet f u.1 ∈ E) : ℝ≥0∞) / c.length = _
  rw [count_first c c (fun i => quartet f i ∈ E), Nat.cast_mul]
  cases c with
  | nil => simp [count]
  | cons a s =>
    exact ENNReal.mul_div_cancel_right (by simp) (ENNReal.natCast_ne_top _)

theorem cloud_front (f : V → L) (qs : List (Quad V) → Q) (cs : List (List (Quad V)))
    {E : Set (Row L)} (me : MeasurableSet E) :
    cloud f qs cs (front ⁻¹' E) = count cs.flatten (fun i => quartet f i ∈ E) := by
  induction cs with
  | nil => simp [count]
  | cons c cs ih =>
    rw [cloud_cons,Measure.add_apply,ih,dust_front _ _ _ me]
    simp [count]

theorem batch_front [Nonempty Q] (h : 0 < cs.flatten.length)
    (f : V → L) (qs : List (Quad V) → Q) :
    (batch f qs cs).map front_meas.aemeasurable = empirical cs.flatten (quartet f) := by
  apply Subtype.ext
  ext E me
  change ((batch f qs cs).map front_meas.aemeasurable : Measure (Row L)) E =
    (empirical cs.flatten (quartet f) : Measure (Row L)) E
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply front_meas me,batch_apply h,
    cloud_front _ _ _ me,empirical_apply h _ me,ENNReal.div_eq_inv_mul]

end
end Aperture101.Motion.Nimbus
