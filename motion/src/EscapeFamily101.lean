import EscapeHessian101
open MeasureTheory Set Filter Topology Metric Rect101 Rect101.Shift 
noncomputable section
namespace Mom101.Escape.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Pt} {g : Pt → E}

namespace Model
variable (P : Model E)

def val : (ℝ × P.L × E) →ₗ[ℝ] C(Pt,E) where
  toFun c := ⟨fun z => c.1 • P.H z z + (c.2.1.val z + c.2.2),by fun_prop⟩
  map_add' a b := by
    ext z
    change (a.1 + b.1) • P.H z z + (a.2.1.val z + b.2.1.val z + (a.2.2 + b.2.2)) =
      a.1 • P.H z z + (a.2.1.val z + a.2.2) + (b.1 • P.H z z + (b.2.1.val z + b.2.2))
    rw [add_smul]; abel
  map_smul' t a := by
    ext z
    change (t * a.1) • P.H z z + (t • a.2.1.val z + t • a.2.2) =
      t • (a.1 • P.H z z + (a.2.1.val z + a.2.2))
    rw [smul_add,smul_add,smul_smul]

def space := LinearMap.range P.val

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ P.space :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range P.val))

theorem coeff {q : C(Pt,E)} (hq : q ∈ P.space) :
    ∃ (c : ℝ) (B : Pt →L[ℝ] E) (_ : B ∈ P.L) (b : E),
      ∀ z, q z = c • P.H z z + (B z + b) := by
  obtain ⟨⟨c,B,b⟩,rfl⟩ := hq
  exact ⟨c,B.val,B.property,b,fun _ => rfl⟩

theorem shifted {q : C(Pt,E)} (hq : q ∈ P.space) (p : Pt) (r : ℝ)
    {q' : C(Pt,E)} (eq : ∀ z, q' z = q (r • (z-p))) : q' ∈ P.space := by
  obtain ⟨c,B,mB,b,h⟩ := P.coeff hq
  have hC : r • B - (2 * c * r ^ 2) • P.H p ∈ P.L :=
    P.L.sub_mem (P.L.smul_mem r mB) (P.L.smul_mem _ (P.maps _))
  refine ⟨⟨c*r^2,⟨_,hC⟩,(c*r^2) • P.H p p + (b - r • B p)⟩,?_⟩
  ext z
  rw [eq,h]
  change (c*r^2) • P.H z z + (r • B z - (2*c*r^2) • P.H p z +
    ((c*r^2) • P.H p p + (b - r • B p))) = _
  simp only [map_smul,map_sub,smul_apply,sub_apply]
  rw [P.symm z p]
  module

theorem plus {p q : C(Pt,E)} (hp : p ∈ P.space) (hq : q ∈ P.space) 
    (z : Pt) (r h : ℝ) {f : C(Pt,E)}
    (eq : ∀ s, f s = p s + h • q (r⁻¹ • (s-z))) : f ∈ P.space := by
  let k : C(Pt,E) := ⟨fun s => q (r⁻¹ • (s-z)),by fun_prop⟩
  rw [show f = p + h • k from ContinuousMap.ext eq]
  exact P.space.add_mem hp (P.space.smul_mem h (P.shifted hq z r⁻¹ (fun _ => rfl)))

theorem along {L : E →L[ℝ] ℝ} {v : Pt}
    (hL : ∀ B ∈ P.L, L (B v) = 0)
    {q : C(Pt,E)} (hq : q ∈ P.space) (z : Pt) (t : ℝ) :
    L (q (z+t • v)) = L (q z) := by
  obtain ⟨c,B,mB,b,h⟩ := P.coeff hq
  rw [h,h]
  simp only [map_add,map_smul,smul_apply,add_apply,P.symm v z,hL B mB,
    hL _ (P.maps z),hL _ (P.maps v)]
  simp

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β : Measure Y}
  {F : C(Y,E →L[ℝ] ℝ)} {a : Y → Pt} {u : Y → ℝ}

theorem kernel [FiniteDimensional ℝ E]
    (test : ∀ B : Pt →L[ℝ] E, (∀ᵐ y ∂β, F y (B (a y)) = 0) → B ∈ P.L)
    {U : Set Pt} (cv : Convex ℝ U) (op : IsOpen U)
    (f : Pt → E) (hf : ContDiff ℝ (2:ℕ) f) (p : PDE U β a F u 0 f) :
    ∃ q ∈ P.space, EqOn f q U := by
  have der (z : Pt) (hz : z ∈ U) : fderiv ℝ f z ∈ P.L := by
    apply test
    filter_upwards [p] with y hy
    simpa only [neg_zero,zero_mul] using hy z hz
  obtain ⟨t,B,mB,b,h⟩ := P.model cv op hf der
  let w : ℝ × P.L × E := ⟨t/2,⟨B,mB⟩,b⟩
  exact ⟨P.val w,⟨w,rfl⟩,fun z hz => by rw [h z hz,add_assoc]; rfl⟩

end Model
end Mom101.Escape.Jet
