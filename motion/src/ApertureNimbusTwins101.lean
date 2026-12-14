import ApertureNimbusFest101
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

/-- Two independent uniform marks of the same card. The first mark
of the card (not the first of the two samples) and the card's parameter
are kept as a common environment. -/
abbrev Hub (L Q : Type) := Row L × Q
abbrev Twin (L Q : Type) := Hub L Q × Row L × Row L

def front (w : Twin L Q) := w.2.1
def back (w : Twin L Q) := w.2.2
def tag (w : Twin L Q) := w.2.1 0
def mate (w : Twin L Q) := w.2.2 0
def pair (w : Twin L Q) := (tag w, mate w)
def home (w : Twin L Q) := w.1

section
variable [TopologicalSpace L] [TopologicalSpace Q]
@[fun_prop] theorem front_cont : Continuous (front (L:=L) (Q:=Q)) :=
  continuous_fst.comp continuous_snd
@[fun_prop] theorem back_cont : Continuous (back (L:=L) (Q:=Q)) :=
  continuous_snd.comp continuous_snd
@[fun_prop] theorem tag_cont : Continuous (tag (L:=L) (Q:=Q)) :=
  (continuous_apply 0).comp front_cont
@[fun_prop] theorem mate_cont : Continuous (mate (L:=L) (Q:=Q)) :=
  (continuous_apply 0).comp back_cont
@[fun_prop] theorem pair_cont : Continuous (pair (L:=L) (Q:=Q)) :=
  tag_cont.prodMk mate_cont
@[fun_prop] theorem home_cont : Continuous (home (L:=L) (Q:=Q)) := continuous_fst
end

variable [MeasurableSpace L] [MeasurableSpace Q] [Nonempty L]
variable {f : V → L} {c : List (Quad V)} {cs : List (List (Quad V))}
    {qs : List (Quad V) → Q}

def root (f : V → L) (qs : List (Quad V) → Q) (c : List (Quad V)) : Hub L Q :=
  ((c.map (quartet f)).headD (Classical.arbitrary (Row L)), qs c)

def twin (f : V → L) (qs : List (Quad V) → Q) (c : List (Quad V))
    (p : Quad V × Quad V) : Twin L Q := (root f qs c,quartet f p.1,quartet f p.2)

omit [MeasurableSpace L] [MeasurableSpace Q] in
theorem root_row (f : V → L) (qs : List (Quad V) → Q) (h : 0 < c.length) :
    ∃ e ∈ c, (root f qs c).1 = quartet f e := by
  cases c with
  | nil => simp at h
  | cons e c => exact ⟨e,List.mem_cons_self,rfl⟩

def dust (f : V → L) (qs : List (Quad V) → Q) (c : List (Quad V)) : Measure (Twin L Q) :=
  (c.length : ℝ≥0∞)⁻¹ • pile (c ×ˢ c) (twin f qs c)

def cloud (f : V → L) (qs : List (Quad V) → Q) (cs : List (List (Quad V))) :
    Measure (Twin L Q) := (cs.map (dust f qs)).sum

theorem dust_apply (f : V → L) (qs : List (Quad V) → Q) (c : List (Quad V))
    {E : Set (Twin L Q)} (me : MeasurableSet E) :
    dust f qs c E = (count (c ×ˢ c) (fun p => twin f qs c p ∈ E) : ℝ≥0∞) / c.length := by
  rw [dust,Measure.smul_apply,pile_apply _ _ me,smul_eq_mul,ENNReal.div_eq_inv_mul]

@[simp] theorem dust_mass (f : V → L) (qs : List (Quad V) → Q) (c : List (Quad V)) :
    dust f qs c univ = c.length := by
  rw [dust,Measure.smul_apply,pile_mass,List.length_product,smul_eq_mul,Nat.cast_mul]
  by_cases h : c.length = 0
  · simp [h]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top _),one_mul]

@[simp] theorem cloud_nil (f : V → L) (qs : List (Quad V) → Q) :
    cloud f qs [] = 0 := rfl

theorem cloud_cons (f : V → L) (qs : List (Quad V) → Q)
    (c : List (Quad V)) (cs : List (List (Quad V))) :
    cloud f qs (c::cs) = dust f qs c + cloud f qs cs := by simp [cloud]

@[simp] theorem cloud_mass (f : V → L) (qs : List (Quad V) → Q) (cs : List (List (Quad V))) :
    cloud f qs cs univ = cs.flatten.length := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [cloud_cons,ih]

def batch [Nonempty Q] (f : V → L) (qs : List (Quad V) → Q)
    (cs : List (List (Quad V))) : ProbabilityMeasure (Twin L Q) :=
  if h : 0 < cs.flatten.length then
    ⟨(cs.flatten.length : ℝ≥0∞)⁻¹ • cloud f qs cs, ⟨by
      rw [Measure.smul_apply,cloud_mass,smul_eq_mul,
        ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (ENNReal.natCast_ne_top _)]⟩⟩
  else
    ⟨Measure.dirac (Classical.arbitrary (Twin L Q)),inferInstance⟩

theorem batch_measure [Nonempty Q] (h : 0 < cs.flatten.length) (f : V → L)
    (qs : List (Quad V) → Q) :
    (batch f qs cs : Measure (Twin L Q)) =
      (cs.flatten.length : ℝ≥0∞)⁻¹ • cloud f qs cs := by
  simp only [batch,h,↓reduceDIte]
  rfl

theorem batch_apply [Nonempty Q] (h : 0 < cs.flatten.length) (f : V → L)
    (qs : List (Quad V) → Q) (E : Set (Twin L Q)) :
    (batch f qs cs : Measure (Twin L Q)) E = (cs.flatten.length : ℝ≥0∞)⁻¹ * cloud f qs cs E := by
  rw [batch_measure h,Measure.smul_apply,smul_eq_mul]

end
end Aperture101.Motion.Nimbus
