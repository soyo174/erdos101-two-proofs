import EscapeLinear101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {x : Y → ℝ}
  {l : C(Y,D →L[ℝ] ℝ)} {P : Pt →L[ℝ] D}

variable {F : C(Y,E →L[ℝ] ℝ)} {A : D →L[ℝ] Pt →L[ℝ] E}

structure Lift (x : Y → ℝ) (l : C(Y,D →L[ℝ] ℝ)) (P : Pt →L[ℝ] D)
    (F : C(Y,E →L[ℝ] ℝ)) (A : D →L[ℝ] Pt →L[ℝ] E) : Prop where
  base : Chart x l P
  obs : ∀ y d v, F y (A d v) = lvl (x y) v * l y d
  full : ∀ b, ∃ d e, b = A d t + A e s
  duplicate : A (P s) t = A (P t) s

namespace Lift

omit [MeasurableSpace Y] in
theorem first (h : Lift x l P F A) (y : Y) (d : D) :
    F y (A d s) = x y * l y d := by simp [h.obs,lvl,s]

omit [MeasurableSpace Y] in
theorem last (h : Lift x l P F A) (y : Y) (d : D) :
    F y (A d t) = l y d := by simp [h.obs,lvl,t]

variable [BorelSpace Y] [IsFiniteMeasure β]

theorem spans (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P) :
    Spans β F := by
  intro w e
  obtain ⟨d,b,rfl⟩ := h.full w
  have k : ∀ᵐ y ∂β, l y d = x y * l y (-b) := by
    filter_upwards [e] with y hy
    rw [map_add,h.last,h.first] at hy
    rw [map_neg]; linear_combination hy
  obtain ⟨r,rfl,eq⟩ := h.base.coeff ro dif k
  rw [show b = -(r • P t) by rw [←eq,neg_neg],map_neg,map_smul,map_smul]
  change r • A (P s) t + -(r • A (P t) s) = 0
  rw [h.duplicate,add_neg_cancel]

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem inj (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P) :
    Function.Injective A := by
  intro d e he
  refine sub_eq_zero.mp (h.base.spans ro dif _ (ae_of_all _ fun y => ?_))
  rw [map_sub,← h.last,he,h.last,sub_self]

theorem symm (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P)
    (v w : Pt) : A (P v) w = A (P w) v := by
  refine sub_eq_zero.mp (h.spans ro dif _ (ae_of_all _ fun y => ?_))
  rw [map_sub,h.obs,h.obs,h.base y,h.base y,mul_comm,sub_self]

theorem core (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P)
    (d e : D) (eq : A d t = A e s) : ∃ r : ℝ, d = r • P s ∧ e = r • P t :=
  h.base.coeff ro dif (ae_of_all _ fun y => by rw [← h.last,eq,h.first])

def frame (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P) : Model E :=
  quad P A (h.base.inj ro) (h.inj ro dif) (h.symm ro dif) (h.core ro dif)

theorem test (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P)
    (B : Pt →L[ℝ] E) (e : ∀ᵐ y ∂β, F y (B (dir (x y))) = 0) :
    B ∈ (h.frame ro dif).L := by
  obtain ⟨a,b,sa⟩ := h.full (B s)
  obtain ⟨u,v,tb⟩ := h.full (B t)
  have k : ∀ᵐ y ∂β, F y (B s) = x y * F y (B t) := by
    filter_upwards [e] with y hy
    rwa [dir_eq,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hy
  have q : ∀ᵐ y ∂β, l y a + x y * l y (b-u) = x y^2 * l y v := by
    filter_upwards [k] with y hy
    rw [sa,tb,map_add,map_add,h.last,h.first,h.last,h.first] at hy
    rw [map_sub]; linear_combination hy
  obtain ⟨r,rfl⟩ := spread ro dif q
  let d := u + r • P s
  have z : B t = A d t := by
    rw [tb,show d = u + r • P s from rfl,map_add,map_smul,map_smul]
    change A u t + r • A (P t) s = A u t + r • A (P s) t
    rw [h.duplicate]
  have w : B s = A d s := by
    refine sub_eq_zero.mp (h.spans ro dif _ ?_)
    filter_upwards [k] with y hy
    rw [map_sub,hy,z,h.last,h.first,sub_self]
  exact ⟨d,by_frame w.symm z.symm⟩

theorem along (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P) (y : Y)
    (B : Pt →L[ℝ] E) (m : B ∈ (h.frame ro dif).L) :
    F y (B (dir (x y))) = 0 := by
  obtain ⟨d,rfl⟩ := m
  change F y (A d (dir (x y))) = 0
  rw [h.obs]; simp [lvl,dir]
end Lift
end Mom101.Escape.Jet
