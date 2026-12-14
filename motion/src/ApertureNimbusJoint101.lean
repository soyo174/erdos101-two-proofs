import ApertureNimbusArea101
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
variable [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [Nonempty L] {ss : ℕ → List V} {tt : ℕ → List (Quad V)} {f : ℕ → V → L}
  {X Y : ℕ → V → ℝ} {W : ℕ → Quad V → ℝ × ℝ} {R : ℝ} {D : ℕ}
  {i j : Fin 4}
variable {x y : C(L,ℝ)} {d : ℕ}
open Burst.Meter (facade trio)

abbrev Row (L : Type) := Fin 4 → L

def Gaps (x : L → ℝ) (v : Row L) : Prop :=
  ∀ i j : Fin 4, i < j → x (v i) + 1 ≤ x (v j)

def Align (x y : L → ℝ) (v : Row L) : Prop :=
  ∃ s t : ℝ, ∀ i, y (v i) = s*x (v i) + t

omit [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem Gaps.inj {x : L → ℝ} {v : Row L} (h : Gaps x v) :
    Function.Injective (fun i => x (v i)) := by
  intro i j e
  change x (v i) = x (v j) at e
  rcases lt_trichotomy i j with p|p|p
  · linarith [h i j p]
  · exact p
  linarith [h j i p]

/-- Continuous on the entire compact row space, not merely on supported rows. -/
def tilt (x y : L → ℝ) (v : Row L) :=
  (y (v 1) - y (v 0)) / max 1 (x (v 1) - x (v 0))

def location (x y : L → ℝ) (v : Row L) : ℝ × ℝ :=
  (tilt x y v, y (v 0) - tilt x y v * x (v 0))

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
@[fun_prop] theorem tilt_continuous (x y : C(L,ℝ)) : Continuous (tilt x y) := by
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ => ne_of_gt
    (lt_of_lt_of_le one_pos (le_max_left _ _))

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem location_continuous (x y : C(L,ℝ)) : Continuous (location x y) :=
  (tilt_continuous x y).prodMk
    ((y.continuous.comp (continuous_apply 0)).sub
      ((tilt_continuous x y).mul (x.continuous.comp (continuous_apply 0))))

omit [MetricSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem location_eq {x y : L → ℝ} {v : Row L} (h : Gaps x v) {s t : ℝ}
    (a : ∀ i,y (v i) = s*x (v i) + t) : location x y v = (s,t) := by
  have g := h 0 1 (by decide)
  have e : tilt x y v = s := by
    rw [tilt,max_eq_right (by linarith : 1 ≤ x (v 1) - x (v 0)),div_eq_iff (by linarith)]
    rw [a,a]
    ring
  rw [location,e,a]
  simp

namespace Panel
variable (p : Panel A ss tt f X Y W x y R d D)
include p

omit [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L] [Nonempty L] in
theorem placed : A.p (fun n => ∀ e ∈ tt n,
    Gaps x (quartet (f n) e) ∧
    (∀ i, y (quartet (f n) e i) = (W n e).1 * x (quartet (f n) e i) + (W n e).2) ∧
    location x y (quartet (f n) e) = W n e) := by
  apply A.more (A.both p.gauge p.labels)
  rintro n ⟨q,lab⟩ e em
  have g : Gaps x (quartet (f n) e) := by
    intro i j h
    rw [quartet,quartet,(lab _ (in_sheet q.raw em _)).1,(lab _ (in_sheet q.raw em _)).1]
    exact (before h).sep q.raw em em
  have a : ∀ i, y (quartet (f n) e i) = (W n e).1 * x (quartet (f n) e i) + (W n e).2 := by
    intro i
    rw [quartet,(lab _ (in_sheet q.raw em _)).1,(lab _ (in_sheet q.raw em _)).2]
    apply q.raw.sh e em
    cases side i <;> simp [CapRoles101.Quad.Uses, CapBall101.convert, name]
  exact ⟨g,a,location_eq g a⟩

theorem joint (u : Season A ss tt f) :
    ∀ᵐ v ∂(u.γ : Measure (Row L)), Gaps x v ∧ Align x y v := by
  have one (i j : Fin 4) (a : i < j) :
      ∀ᵐ v ∂(u.γ : Measure (Row L)), x (v i) + 1 ≤ x (v j) := by
    refine weak_closed u.rows (E:={v | x (v i) + 1 ≤ x (v j)})
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    exact (eventual_iff _).mpr (A.more (A.both p.length p.placed) fun _ b =>
      ⟨b.1,fun e em => (b.2 e em).1 i j a⟩)
  have gap : ∀ᵐ v ∂(u.γ : Measure (Row L)), Gaps x v := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (one i j)
  have line (i : Fin 4) : ∀ᵐ v ∂(u.γ : Measure (Row L)),
      y (v i) = (location x y v).1 * x (v i) + (location x y v).2 := by
    have c := location_continuous x y
    refine weak_closed u.rows (E:={v | y (v i) = (location x y v).1 * x (v i) +
      (location x y v).2}) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    filter_upwards [(eventual_iff _).mpr p.length,(eventual_iff _).mpr p.placed] with n h r
    refine ⟨h,fun e em => ?_⟩
    simp only [(r e em).2.2]
    exact (r e em).2.1 i
  filter_upwards [gap,ae_all_iff.mpr line] with v g a
  exact ⟨g,_,_,a⟩

end Panel

theorem Panel.cloud [CompactSpace L] (p : Panel A ss tt f X Y W x y R d D) :
    ∃ u : Season A ss tt f, ∃ C : Cloud L,
      C.ν = u.ν ∧ C.x = x ∧ C.y = y ∧
      (∀ᵐ w ∂(u.γ : Measure (Fin 4 → L)),
        (∀ i j : Fin 4, i < j → C.x (w i)+1 ≤ C.x (w j)) ∧
        ∃ s t : ℝ, ∀ i, C.y (w i) = s*C.x (w i) + t) ∧
      ∃ K : ℝ, C.K ≤ K ∧ ∀ i j : Fin 4, i ≠ j →
        let η := (u.γ : Measure (Fin 4 → L)).map (two i j)
        η ≤ ENNReal.ofReal K • C.ν.prod C.ν ∧
        η.map (C.rank ∘ C.point) ≤ ENNReal.ofReal K • volume := by
  obtain ⟨u⟩ := harvest A ss tt f
  obtain ⟨C,v,c,b⟩ := p.chart u
  refine ⟨u,C,v,c,b,?_,p.budget u C v c⟩
  rw [c,b]
  exact p.joint u

end
end Aperture101.Motion.Nimbus
