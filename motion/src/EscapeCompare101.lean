import EscapeVector101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {x : Y → ℝ}
  {l : C(Y,D →L[ℝ] ℝ)} {P : Pt →L[ℝ] D}

variable [BorelSpace Y] [IsFiniteMeasure β] {F : C(Y,E →L[ℝ] ℝ)}
  {A : D →L[ℝ] Pt →L[ℝ] E}

theorem cubic_all {a b c d : ℝ} {y : Fin 4 → ℝ} (inj : Function.Injective y)
    (h : ∀ i, a + y i * (b + y i * (c + y i * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain rfl := cubic inj h
  obtain rfl : c = 0 := cubic (a := 0) (b := a) (c := b) inj
    (fun i => by linear_combination y i * h i)
  obtain rfl : b = 0 := cubic (a := 0) (b := 0) (c := a) inj
    (fun i => by linear_combination (y i)^2 * h i)
  have hz := h 0
  simpa using hz

def constantTerm (P : Pt →L[ℝ] D) (w : Four D) (p : Pt) :=
  w.1 + p.2 • w.2.2.1 + (w.2.2.2*p.2) • P p

def variableTerm (P : Pt →L[ℝ] D) (w : Four D) (p : Pt) :=
  w.2.1 + p.1 • w.2.2.1 + (w.2.2.2*p.1) • P p

omit [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure β] in
theorem Lift.decompose (h : Lift x l P F A) (w : Four D) (p : Pt) (y : Y) :
    F y (represent A P p w) =
    l y (constantTerm P w p) + x y * l y (variableTerm P w p) := by
  change F y (A w.1 t + A w.2.1 s + A w.2.2.1 p + w.2.2.2 • A (P p) p) = _
  simp only [constantTerm,variableTerm,map_smul,map_add,smul_eq_mul,h.last,h.first,h.obs,
    h.base y,lvl]
  ring

theorem Lift.coef (h : Lift x l P F A) (ro : Rows β x l) (dif : Diffuse β l P)
    {w v : Four D} {g : D} {p : Pt}
    (eq : represent A P p v = A g t + p.1 • represent A P p w) :
    ∃ c : ℝ, variableTerm P v p - p.1 • variableTerm P w p = c • P t := by
  obtain ⟨c,_,k⟩ := h.base.coeff ro dif
    (d := g + p.1 • constantTerm P w p - constantTerm P v p)
    (e := variableTerm P v p - p.1 • variableTerm P w p) (by
      refine ae_of_all _ fun y => ?_
      have q := congrArg (F y) eq
      rw [h.decompose,map_add,h.last,map_smul,smul_eq_mul,h.decompose] at q
      simp only [map_smul,map_add,map_sub,smul_eq_mul]
      linear_combination -q)
  exact ⟨c,k⟩

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.constant (h : Chart x l P) (ro : Rows β x l) (dif : Diffuse β l P)
    (u : D) (eq : ∀ y z, l y u = l z u) : ∃ c : ℝ, u = c • P t := by
  obtain ⟨y,_,_,_,_⟩ := ro.witness (ae_of_all _ fun _ => trivial)
  refine ⟨l y u,sub_eq_zero.mp (h.spans ro dif _ (ae_of_all _ fun z => ?_))⟩
  rw [map_sub,map_smul,h.last,smul_eq_mul,mul_one,eq z y,sub_self]

omit [BorelSpace Y] [IsFiniteMeasure β] in
theorem Chart.agree (h : Chart x l P) (ro : Rows β x l) (dif : Diffuse β l P)
    {p : Fin 4 → Pt} {w v : Four D} (inj : Function.Injective (fun i => (p i).1))
    (eq : ∀ i, ∃ c : ℝ, variableTerm P v (p i) - (p i).1 • variableTerm P w (p i) = c • P t) :
    w.2.2.2 = 0 ∧ ∃ (a b c : ℝ),
      v.2.1 = a • P t ∧ v.2.2.1 - w.2.1 = b • P t ∧
      w.2.2.1 - v.2.2.2 • P s = c • P t := by
  have k (y z : Y) :
      l y v.2.1 - l z v.2.1 = 0 ∧
      l y (v.2.2.1 - w.2.1) - l z (v.2.2.1 - w.2.1) = 0 ∧
      l z (w.2.2.1 - v.2.2.2 • P s) - l y (w.2.2.1 - v.2.2.2 • P s) = 0 ∧
      w.2.2.2 * (x z - x y) = 0 := by
    apply cubic_all inj
    intro i
    obtain ⟨c,hc⟩ := eq i
    have d (r : Y) := congrArg (l r) hc
    simp only [variableTerm,map_sub,map_add,map_smul,h _,lvl,smul_eq_mul,t] at d
    simp only [map_sub,map_smul,h.first,smul_eq_mul]
    linear_combination d y - d z
  obtain ⟨y,z,ne,_,_⟩ := ro.witness (ae_of_all _ fun _ => trivial)
  obtain ⟨a,ha⟩ := h.constant ro dif _ (fun u v => sub_eq_zero.mp (k u v).1)
  obtain ⟨b,hb⟩ := h.constant ro dif _ (fun u v => sub_eq_zero.mp (k u v).2.1)
  obtain ⟨c,hc⟩ := h.constant ro dif _ (fun u v => sub_eq_zero.mp (k v u).2.2.1)
  exact ⟨(mul_eq_zero.mp (k z y).2.2.2).resolve_right (sub_ne_zero.mpr ne),a,b,c,ha,hb,hc⟩
end Mom101.Escape.Jet
