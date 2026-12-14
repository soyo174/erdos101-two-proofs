import EscapeRows101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {x : Y → ℝ}
  {l : C(Y,D →L[ℝ] ℝ)} {P : Pt →L[ℝ] D}

variable [BorelSpace Y] [IsFiniteMeasure β]

def Chart (x : Y → ℝ) (l : C(Y,D →L[ℝ] ℝ)) (P : Pt →L[ℝ] D) : Prop :=
  ∀ y v, l y (P v) = lvl (x y) v

omit [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.first (h : Chart x l P) (y) : l y (P s) = x y := by
  simp [h y, lvl, s]

omit [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.last (h : Chart x l P) (y) : l y (P t) = 1 := by
  simp [h y, lvl, t]

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem Rows.witness (h : Rows β x l) {p : Y → Prop} (hp : ∀ᵐ y ∂β, p y) :
    ∃ y z, x y ≠ x z ∧ p y ∧ p z := by
  obtain ⟨ρ,nz,m,_,row⟩ := h
  have : (ae ρ).NeBot := ae_neBot.mpr nz
  have all (i : Fin 4) := ae_of_ae_map (measurable_pi_apply i).aemeasurable ((m i).ae_le hp)
  obtain ⟨w,⟨inj,_⟩,h,k⟩ := (row.and ((all 0).and (all 1))).exists
  exact ⟨w 0,w 1,inj.ne (by decide),h,k⟩

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.inj (h : Chart x l P) (ro : Rows β x l) : Function.Injective P := by
  obtain ⟨y,z,ne,_,_⟩ := ro.witness (ae_of_all _ fun _ => trivial)
  intro u v eq
  have e (w : Y) := congrArg (l w) eq
  simp only [h _,lvl] at e
  have a : u.1 = v.1 := by
    apply (mul_right_cancel₀ (sub_ne_zero.mpr ne))
    linear_combination e y - e z
  exact Prod.ext a (by rw [a] at e; exact add_left_cancel (e y))

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.spans (h : Chart x l P) (ro : Rows β x l) (dif : Diffuse β l P) :
    Spans β l := by
  intro d q
  by_cases k : ∃ c : ℝ, d = c • P t
  · obtain ⟨c,rfl⟩ := k
    obtain ⟨y,_,_,w,_⟩ := ro.witness q
    simp only [map_smul,smul_eq_mul,h.last,mul_one] at w
    rw [w,zero_smul]
  · have ne : ∀ᵐ y ∂β, l y d ≠ 0 := by rw [ae_iff]; simpa using dif d k 0
    obtain ⟨_,_,_,⟨a,b⟩,_⟩ := ro.witness (q.and ne)
    exact (b a).elim

theorem Chart.coeff (h : Chart x l P) (ro : Rows β x l) (dif : Diffuse β l P)
    {d e : D} (c : ∀ᵐ y ∂β, l y d = x y * l y e) :
    ∃ r : ℝ, d = r • P s ∧ e = r • P t := by
  obtain ⟨r,rfl⟩ := spread ro dif (a := 0) (b := d) (c := e)
    (by filter_upwards [c] with y hy; rw [map_zero,hy]; ring)
  refine ⟨r,sub_eq_zero.mp (h.spans ro dif _ ?_),rfl⟩
  filter_upwards [c] with y hy
  rw [map_sub,hy,map_smul,map_smul,h.first,h.last,smul_eq_mul,smul_eq_mul]
  ring

theorem Chart.test (h : Chart x l P) (ro : Rows β x l) (dif : Diffuse β l P)
    (B : Pt →L[ℝ] D) (e : ∀ᵐ y ∂β, l y (B (dir (x y))) = 0) :
    B ∈ (basic P (h.inj ro)).L := by
  obtain ⟨r,hr,kr⟩ := h.coeff ro dif (d := B s) (e := B t)
    (by filter_upwards [e] with y hy
        rwa [dir_eq,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hy)
  exact Submodule.mem_span_singleton.mpr ⟨r,by_frame hr.symm kr.symm⟩

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.along (h : Chart x l P) (ro : Rows β x l) (y : Y)
    (B : Pt →L[ℝ] D) (m : B ∈ (basic P (h.inj ro)).L) :
    l y (B (dir (x y))) = 0 := by
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
  change l y (r • P (dir (x y))) = 0
  rw [map_smul,h y]
  simp [lvl,dir]
end Mom101.Escape.Jet
