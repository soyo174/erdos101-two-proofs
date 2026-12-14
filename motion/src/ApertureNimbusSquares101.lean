import ApertureNimbusDust101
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

omit [MeasurableSpace L] [MeasurableSpace Q] [Nonempty L] in
theorem square_compare (m k : ℕ) (b : ℝ≥0∞) (h : 0<m) (bp : b≠0) (bf : b≠∞) :
    ((k*m:ℕ):ℝ≥0∞)/m ≤
      b * (((m*m:ℕ):ℝ≥0∞)/m) + b⁻¹ * (((k*k:ℕ):ℝ≥0∞)/m) := by
  have hn : (m:ℝ≥0∞) ≠ 0 := by exact_mod_cast h.ne'
  have hf := ENNReal.natCast_ne_top m
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul, ENNReal.mul_div_cancel_right hn hf,
    ENNReal.mul_div_cancel_right hn hf]
  by_cases a : (k:ℝ≥0∞) ≤ b*m
  · exact a.trans le_self_add
  apply le_trans _ le_add_self
  rw [←ENNReal.div_eq_inv_mul,ENNReal.le_div_iff_mul_le (Or.inl bp) (Or.inl bf),
    ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl hf),mul_assoc]
  exact mul_le_mul_right (le_of_not_ge a) _

theorem dust_square (f : V → L) (qs : List (Quad V) → Q)
    (cp : 0 < c.length) {F : Set (Hub L Q)} (mf : MeasurableSet F)
    {U : Set L} (mu : MeasurableSet U) (b : ℝ≥0∞) (bp : b≠0) (bf : b≠∞) :
    dust f qs c {t | home t ∈ F ∧ tag t ∈ U} ≤ b * dust f qs c {t | home t ∈ F} +
    b⁻¹ * dust f qs c {t | home t∈ F ∧ tag t∈ U ∧ mate t ∈ U} := by
  classical
  change dust f qs c (home ⁻¹' F ∩ tag ⁻¹' U) ≤ b * dust f qs c (home ⁻¹' F) +
    b⁻¹ * dust f qs c (home ⁻¹' F ∩ (tag ⁻¹' U ∩ mate ⁻¹' U))
  rw [dust_apply _ _ _ ((home_meas mf).inter (tag_meas mu)),dust_apply _ _ _ (home_meas mf),
    dust_apply _ _ _ ((home_meas mf).inter ((tag_meas mu).inter (mate_meas mu)))]
  let p := fun i : Quad V => quartet f i 0 ∈ U
  change (count (c ×ˢ c) (fun a => root f qs c ∈ F ∧ p a.1) : ℝ≥0∞) / c.length ≤
    b * ((count (c ×ˢ c) (fun _ => root f qs c ∈ F):ℝ≥0∞) / c.length) +
      b⁻¹ * ((count (c ×ˢ c) (fun a => root f qs c ∈ F ∧ p a.1 ∧ p a.2):ℝ≥0∞)/c.length)
  by_cases h : root f qs c ∈ F
  · simp only [h,true_and,count_first c c p,count_every,List.length_product,count_cross c c p p]
    exact square_compare _ _ b cp bp bf
  simp [h,count]

theorem cloud_square (f : V → L) (qs : List (Quad V) → Q)
    (cp : ∀c∈cs,0<c.length) {F : Set (Hub L Q)} (mf : MeasurableSet F)
    {U : Set L} (mu : MeasurableSet U) (b : ℝ≥0∞) (bp : b≠0) (bf : b≠∞) :
    cloud f qs cs {t | home t ∈ F ∧ tag t ∈ U} ≤ b * cloud f qs cs {t | home t ∈ F} +
    b⁻¹ * cloud f qs cs {t | home t∈ F ∧ tag t∈ U ∧ mate t ∈ U} := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨a,z⟩ := List.forall_mem_cons.mp cp
    rw [cloud_cons,Measure.add_apply,Measure.add_apply,Measure.add_apply,mul_add,mul_add,
      add_add_add_comm]
    exact add_le_add (dust_square f qs a mf mu b bp bf) (ih z)

theorem batch_square [Nonempty Q] (f : V → L) (qs : List (Quad V) → Q)
    (cp : ∀c∈cs,0<c.length) (hp : 0 < cs.flatten.length)
    {F : Set (Hub L Q)} (mf : MeasurableSet F)
    {U : Set L} (mu : MeasurableSet U) (b : ℝ≥0∞) (bp : b≠0) (bf : b≠∞) :
    let μ := (batch f qs cs : Measure (Twin L Q))
    μ {t | home t ∈ F ∧ tag t ∈ U} ≤ b * μ {t | home t ∈ F} +
    b⁻¹ * μ {t | home t∈ F ∧ tag t∈ U ∧ mate t ∈ U} := by
  dsimp only
  rw [batch_apply hp,batch_apply hp,batch_apply hp,mul_left_comm b,mul_left_comm b⁻¹,←mul_add]
  exact mul_le_mul_right (cloud_square f qs cp mf mu b bp bf) _

end
end Aperture101.Motion.Nimbus
