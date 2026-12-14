import ApertureNimbusRent101
import ApertureNimbusRoll101
namespace Aperture101.Motion.Nimbus
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Germ (Ultra)
open Foyer Array101
open CapAD101 (Quad)
open Array101.Hol (count)
open Rect101.Shift.Cut.Sight (Cloud)
open ProbabilityTheory
open Burst.Meter (Cards)
open Array101.Wave (Strong)
noncomputable section
set_option maxHeartbeats 1000000
variable {A : Ultra} {V L : Type}
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {x y : C(L,ℝ)} {d m : ℕ}
  {Q : Type} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q]
    [BorelSpace Q] [Nonempty Q] {G : Q → Plane × L → ℝ}


theorem count_lanes {J:Type} (s:List V) (t:List J) (p:V×J→Prop)
    (M:ℕ) (h:∀i∈s,M*count t (fun j=>p (i,j))≤t.length) :
    M*count (s ×ˢ t) p ≤ s.length*t.length := by
  classical
  induction s with
  | nil => simp [count]
  | cons i s ih =>
    have b := Nat.add_le_add (h i List.mem_cons_self) (ih (List.forall_mem_cons.mp h).2)
    rw [List.product_cons]
    simp only [count,List.filter_append,List.length_append,List.filter_map,List.length_map,
      Nat.mul_add,List.length_cons,Nat.add_mul,Nat.one_mul] at b ⊢
    exact b.trans_eq (Nat.add_comm _ _)

omit [MetricSpace L] [BorelSpace L] [SecondCountableTopology L] [MetricSpace Q]
    [CompactSpace Q] [BorelSpace Q] [Nonempty Q] in
theorem cloud_short (M:ℕ) (f:V→L) (q:List (Quad V)→Q) (cs:List (List (Quad V)))
    (S:Set (Twin L Q)) (ms:MeasurableSet S)
    (h:∀c∈cs,∀i∈c,M*count c (fun j=>twin f q c (i,j)∈S)≤c.length) :
    (M:ℝ≥0∞) * cloud f q cs S ≤ cs.flatten.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [cloud_cons,Measure.add_apply,mul_add,List.flatten_cons,List.length_append,Nat.cast_add]
    refine add_le_add ?_ (ih (List.forall_mem_cons.mp h).2)
    rw [dust_apply _ _ _ ms,div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv]
    by_cases e : c.length=0
    · simp [List.length_eq_zero_iff.mp e,count]
    rw [ENNReal.div_le_iff (by exact_mod_cast e) (ENNReal.natCast_ne_top _)]
    exact_mod_cast count_lanes c c (fun p=>twin f q c p∈S) M (h c List.mem_cons_self)

theorem Roll.marginal (r:Roll A ss tt f X W G)
    (p:Panel A ss tt f X Y W x y R d D) (μ:ProbabilityMeasure (Twin L Q))
    (conv:Tendsto (fun n=>batch (f n) (r.qs n) (r.cs n)) (asFilter A) (𝓝 μ))
    (u:Season A ss tt f) :
    (μ:Measure (Twin L Q)).map front ≤ (r.B:ℝ≥0∞) • (u.γ:Measure (Row L)) := by
  have c:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ conv front_cont
  rw [←ProbabilityMeasure.toMeasure_map μ front_meas.aemeasurable]
  refine weak_le r.bp c u.rows ?_
  filter_upwards [(eventual_iff _).mpr r.free,(eventual_iff _).mpr p.gauge,
    (eventual_iff _).mpr (p.large 1),(eventual_iff _).mpr p.length] with n h g b l
  have paid:=paid_nonempty b h.1
  rw [batch_front paid]
  have size:(tt n).length≤r.B*(r.cs n).flatten.length:=by
    have k:=(Hol.Physical.sides g.raw.gr).2.2
    rw [pow_two] at k
    exact k.trans h.1.large
  exact empirical_subsample id h.1.clean (fun _ q=>h.1.sub q) (fun _ _ _ _ z=>z)
    l paid size (quartet (f n))

theorem Roll.rare (r:Roll A ss tt f X W G)
    (p:Panel A ss tt f X Y W x y R d D) (μ:ProbabilityMeasure (Twin L Q))
    (conv:Tendsto (fun n=>batch (f n) (r.qs n) (r.cs n)) (asFilter A) (𝓝 μ)) :
    ∀ᵐ v ∂ (μ:Measure (Twin L Q)).map pair,x v.1 ≠ x v.2 := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M mp
  obtain ⟨N,np,η,ep,no⟩:=Cards.rare (Array101.Abel.realExclude V) (Entry101.cages V ℝ)
    (Array101.Hol.Physical.descent_real V) Entry101.real_supremum R r.B M .A
  let U:Set (L×L):={v | |x v.2-x v.1|<η}
  have op:IsOpen U:=isOpen_lt (by fun_prop) continuous_const
  have inc:{v:L×L| x v.1=x v.2}⊆U := by
    intro v h
    change x v.1=x v.2 at h
    simpa [U,h] using ep
  refine (measure_mono inc).trans ?_
  have c:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ conv pair_cont
  rw [←ProbabilityMeasure.toMeasure_map μ pair_meas.aemeasurable]
  apply weak_open c op
  filter_upwards [(eventual_iff _).mpr r.free,(eventual_iff _).mpr p.gauge,
    (eventual_iff _).mpr (p.large 1),(eventual_iff _).mpr p.labels,
    r.large.eventually (eventually_ge_atTop N)] with n h g b attrs k
  have paid:=paid_nonempty b h.1
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply pair_meas op.measurableSet,
      batch_apply paid,ENNReal.inv_mul_le_iff (by exact_mod_cast paid.ne') (ENNReal.natCast_ne_top _),
      ← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast mp.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),mul_comm]
  refine cloud_short _ _ _ _ _ (pair_meas op.measurableSet) ?_
  intro t ht i hi
  refine (Nat.mul_le_mul_left M (Hol.count_mono t ?_)).trans
    (no k g.raw h.1 t ht (x (f n i.a))).le
  intro j hj u
  change |x (f n j.a) - x (f n i.a)| < η at u
  have jj:j.a∈ss n:=in_sheet g.raw ((h.1.bounds ht).1 hj) .A
  rw [(attrs j.a jj).1] at u
  exact abs_le.mp u.le
end
end Aperture101.Motion.Nimbus

#print axioms Aperture101.Motion.Nimbus.count_lanes
#print axioms Aperture101.Motion.Nimbus.cloud_short
#print axioms Aperture101.Motion.Nimbus.Roll.marginal
#print axioms Aperture101.Motion.Nimbus.Roll.rare