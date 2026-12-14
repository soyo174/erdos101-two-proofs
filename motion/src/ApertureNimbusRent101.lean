import ApertureNimbusTabulate101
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
open Variation (tot)
variable {s : List V} {t : List (Quad V)}
  {X : V → ℝ} {W : Quad V → Plane} {B m u : ℕ} {ε : ℝ}

omit [Nonempty L] in
theorem pile_integral (s : List V) (f : V → L) (g : L → ℝ)
    (mg : Measurable g) (ng : ∀a, 0 ≤ g a) :
    (∫⁻ a, ENNReal.ofReal (g a) ∂pile s f) =
      ENNReal.ofReal (tot s (fun i => g (f i))) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [pile_cons,lintegral_add_measure,lintegral_dirac' _ mg.ennreal_ofReal,ih,
      Variation.tc, ENNReal.ofReal_add (ng _) (Variation.nn fun _ _ => ng _)]

omit [Nonempty L] in
theorem empirical_integral [Nonempty L] (sp : 0<s.length) (f : V → L) (g : L → ℝ)
    (mg : Measurable g) (ng : ∀a, 0 ≤ g a) :
    (∫⁻ a, ENNReal.ofReal (g a) ∂(empirical s f : Measure L)) =
      ENNReal.ofReal ((s.length:ℝ)⁻¹ * tot s (fun i => g (f i))) := by
  have sp' : 0 < (s.length:ℝ) := by exact_mod_cast sp
  rw [empirical_measure sp,lintegral_smul_measure,smul_eq_mul,pile_integral _ _ _ mg ng,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos sp', ENNReal.ofReal_natCast]

theorem cloud_integral (cs : List (List (Quad V))) (f : V → L) (qs : List (Quad V) → Q)
    (hp : ∀c∈cs,0<c.length) (g : Twin L Q → ℝ) (mg : Measurable g) (ng : ∀a, 0 ≤ g a) :
    (∫⁻ a, ENNReal.ofReal (g a) ∂cloud f qs cs) =
      ENNReal.ofReal (tot cs (fun c => (c.length:ℝ)⁻¹ *
        tot (c ×ˢ c) (fun p => g (twin f qs c p)))) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h,r⟩ := List.forall_mem_cons.mp hp
    have cp : 0 < (c.length:ℝ) := by exact_mod_cast h
    rw [cloud_cons,lintegral_add_measure,ih r,dust,lintegral_smul_measure,smul_eq_mul,
      pile_integral _ _ _ mg ng,Variation.tc,
      ENNReal.ofReal_add (mul_nonneg (by positivity) (Variation.nn fun _ _ => ng _))
        (Variation.nn fun _ _ => mul_nonneg (by positivity) (Variation.nn fun _ _ => ng _)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos cp, ENNReal.ofReal_natCast]

theorem batch_integral [Nonempty Q] (hp : ∀c∈cs,0<c.length) (h : 0 < cs.flatten.length)
    (f : V → L) (qs : List (Quad V) → Q)
    (g : Twin L Q → ℝ) (mg : Measurable g) (ng : ∀a, 0 ≤ g a) :
    (∫⁻ a, ENNReal.ofReal (g a) ∂(batch f qs cs : Measure (Twin L Q))) =
      ENNReal.ofReal ((cs.flatten.length:ℝ)⁻¹ *
        tot cs (fun c => (c.length:ℝ)⁻¹ * tot (c ×ˢ c) (fun p => g (twin f qs c p)))) := by
  have cp : 0 < (cs.flatten.length:ℝ) := by exact_mod_cast h
  rw [batch_measure h,lintegral_smul_measure,smul_eq_mul,cloud_integral _ _ _ hp _ mg ng,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos cp, ENNReal.ofReal_natCast]

omit [MeasurableSpace L] [MeasurableSpace Q] [Nonempty L] in
theorem paid_nonempty (sp:0<s.length) (b:Cards s t X W B m u ε cs) : 0<cs.flatten.length := by
  by_contra! z
  have h := b.large
  rw [Nat.eq_zero_of_le_zero z,mul_zero] at h
  exact lt_irrefl _ ((Nat.mul_pos sp sp).trans_le h)

theorem paid_test [Nonempty Q] (b : Cards s t X W B m u ε cs)
    (sp : 0<s.length) (mp : 0<m) (h : ∀e∈t,e.a∈s) (f : V → L)
    (qs : List (Quad V) → Q) (x : L → ℝ) (mx : Measurable x)
    (xf : ∀i∈s,x (f i)=X i)
    (a : ℝ) (ap : 0 < a) (au : 1 ≤ (u:ℝ)*a)
    (g : L × L → ℝ) (mg : Measurable g) (ng : ∀z, 0 ≤ g z) :
    (∫⁻ w, ENNReal.ofReal (max (|x (mate w)-x (tag w)|-a) 0 * g (pair w))
      ∂(batch f qs cs : Measure (Twin L Q))) ≤
       (B:ℝ≥0∞)^2 * (∫⁻ z, ENNReal.ofReal (g z)
         ∂(empirical s f : Measure L).prod (empirical s f : Measure L)) := by
  have met : Measurable (fun w : Twin L Q =>
      max (|x (mate w)-x (tag w)|-a) 0 * g (pair w)) :=
    ((((continuous_abs.measurable.comp ((mx.comp mate_meas).sub (mx.comp tag_meas)))).sub measurable_const).max
      measurable_const).mul (mg.comp pair_meas)
  have big := paid_nonempty sp b
  have pp : 0 < (s ×ˢ s).length := by rw [List.length_product]; exact Nat.mul_pos sp sp
  rw [batch_integral (fun c hc => mp.trans_le (b.sizes c hc).1) big f qs _ met
      (fun _ => mul_nonneg (le_max_right _ _) (ng _)),
    empirical_product sp sp,empirical_integral pp _ _ mg ng,
    ← ENNReal.ofReal_natCast B,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let w : V × V → ℝ := fun p => g (f p.1, f p.2)
  have bound := cost_total b h w (fun _ _ => ng _) a ap au
  have ineq : (cs.flatten.length:ℝ)⁻¹ * B ≤ (B:ℝ)^2 * ((s ×ˢ s).length:ℝ)⁻¹ := by
    rw [List.length_product,Nat.cast_mul,← div_eq_inv_mul,← div_eq_mul_inv]
    have sp' : 0 < (s.length:ℝ) := by exact_mod_cast sp
    have fp : 0 < (cs.flatten.length:ℝ) := by exact_mod_cast big
    rw [div_le_div_iff₀ fp (by positivity)]
    have z : (s.length:ℝ)*s.length ≤ (B:ℝ)*cs.flatten.length := by exact_mod_cast b.large
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound
    (by positivity : 0 ≤ (cs.flatten.length:ℝ)⁻¹)).trans ?_)
  · apply le_of_eq
    congr 1
    apply Variation.same
    intro c hc
    congr 1
    apply Variation.same
    intro p hp
    have hit (i) (e : i ∈ c) := xf i.a (h _ (b.sub (List.mem_flatten.mpr ⟨c,hc,e⟩)))
    change max (|x (f p.2.a)-x (f p.1.a)|-a) 0 * w (p.1.a,p.2.a) = _
    rw [hit _ (List.mem_product.mp hp).1,hit _ (List.mem_product.mp hp).2]
  · rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ineq (Variation.nn fun _ _ => ng _)

end
end Aperture101.Motion.Nimbus
