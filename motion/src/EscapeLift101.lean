import EscapeQuad101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y} {x : Y → ℝ}
  {l : C(Y,D →L[ℝ] ℝ)} {P : Pt →L[ℝ] D}

namespace Chart
variable (x : C(Y,ℝ)) (l : C(Y,D →L[ℝ] ℝ)) (P : Pt →L[ℝ] D)
    (m : D →L[ℝ] ℝ)
abbrev W (m : D →L[ℝ] ℝ) := D × m.ker

def testMap : C(Y, W m →L[ℝ] ℝ) :=
  let a := ContinuousLinearMap.fst ℝ D m.ker
  let b := m.ker.subtypeL.comp (ContinuousLinearMap.snd ℝ D m.ker)
  ⟨fun i => (l i).comp a + x i • (l i).comp b,by
    exact (l.continuous.clm_comp continuous_const).add
      (x.continuous.smul (l.continuous.clm_comp continuous_const))⟩

def project (hm : m (P t) = 1) : D →ₗ[ℝ] m.ker where
  toFun d := ⟨d - m d • P t,by change m (d - m d • P t) = 0; rw [map_sub,map_smul,hm,
    smul_eq_mul,mul_one,sub_self]⟩
  map_add' a b := by apply Subtype.ext; change a + b - m (a+b) • P t =
      (a - m a • P t)+(b - m b • P t); rw [map_add,add_smul]; abel
  map_smul' c d := by
    apply Subtype.ext
    change c • d - m (c • d) • P t = c • (d - m d • P t)
    rw [map_smul,smul_eq_mul,smul_sub,smul_smul]

def lane (hm : m (P t) = 1) (d : D) : Pt →L[ℝ] W m :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (m d • P s, project P m hm d) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d,0)

variable [FiniteDimensional ℝ D]
def liftMap (hm : m (P t) = 1) : D →L[ℝ] Pt →L[ℝ] W m :=
  LinearMap.toContinuousLinearMap (show D →ₗ[ℝ] Pt →L[ℝ] W m from {
    toFun := lane P m hm
    map_add' := by
      intro d e
      apply ContinuousLinearMap.ext; intro z
      apply Prod.ext <;> simp [lane,add_smul,smul_add]
      abel
    map_smul' := by
      intro c d
      apply ContinuousLinearMap.ext; intro z
      simp only [lane,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,
        RingHom.id_apply,smul_eq_mul,smul_add]
      congr 1
      · rw [←smul_smul,show (c • m d • P s,c • project P m hm d) =
            c • (m d • P s,project P m hm d) from rfl, smul_comm]
      · rw [show (c • d,(0 : m.ker)) = c • (d,(0 : m.ker)) from
            Prod.ext rfl (smul_zero _).symm,smul_comm]
  })

theorem lift_s (hm : m (P t) = 1) (d : D) :
    liftMap P m hm d s = (m d • P s, project P m hm d) := by
  change lane P m hm d s = _
  simp [lane,s]

theorem lift_t (hm : m (P t) = 1) (d : D) :
    liftMap P m hm d t = (d,0) := by
  change lane P m hm d t = _
  simp [lane,t]

omit [MeasurableSpace Y] in
theorem canonical (hm : m (P t) = 1) (base : Chart x l P) :
    Lift x l P (testMap x l m) (liftMap P m hm) where
  base := base
  obs i d v := by
    have f (w : W m) : testMap x l m i w = l i w.1 + x i * l i w.2.val := rfl
    rw [expand _ v,lift_s,lift_t,map_add,map_smul,map_smul,f,f]
    simp [project,base.first,base.last,lvl]
    ring
  full w := by
    rcases w with ⟨d,u⟩
    refine ⟨d,u.val,?_⟩
    have z : m u.val = 0 := u.property
    rw [lift_t,lift_s,z,zero_smul]
    have e : project P m hm u.val = u := by apply Subtype.ext; simp [project,z]
    rw [e]; exact Prod.ext (add_zero _).symm (zero_add _).symm
  duplicate := by
    rw [lift_t,lift_s,hm,one_smul]
    exact Prod.ext rfl (Subtype.ext (by simp [project,hm]))
end Chart
end Mom101.Escape.Jet
