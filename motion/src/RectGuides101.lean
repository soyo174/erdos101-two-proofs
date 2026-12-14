import RectCompare101
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Rect101.Shift.Cut.Sight.Cloud
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

structure Guides (Φ : Pt → Pt) (w o : Pt) where
  v : Pt
  u : Pt
  k : Pt
  x : ℝ
  y : ℝ
  z : ℝ
  xy : x ≠ y
  yz : y ≠ z
  xz : x ≠ z
  vu : wedge v u ≠ 0
  ku : wedge k u ≠ 0
  vk : wedge v k ≠ 0
  first : Compares Φ w x v
  second : Compares Φ w y u
  third : Compares Φ w z k
  base : Φ o = w
  dense : ∀ a, ∃ p, Trace Φ w (𝓝[>] 0) p a
  plus : ℝ → Pt
  minus : ℝ → Pt
  go : Trace Φ w (𝓝[>] 0) plus k
  back : Trace Φ w (𝓝[>] 0) minus (-k)
  sp : Tendsto plus (𝓝[>] 0) (𝓝 o)
  sm : Tendsto minus (𝓝[>] 0) (𝓝 o)

variable {Φ : Pt → Pt} {w o : Pt}

namespace Guides
variable (G : Guides Φ w o)
def a := wedge G.k G.u / wedge G.v G.u
def b := wedge G.v G.k / wedge G.v G.u
def c := (G.z-G.y)/(G.x-G.y)
def d := (G.x-G.z)/(G.x-G.y)
theorem an : G.a ≠ 0 := div_ne_zero G.ku G.vu
theorem bn : G.b ≠ 0 := div_ne_zero G.vk G.vu
theorem cn : G.c ≠ 0 := div_ne_zero (sub_ne_zero.mpr G.yz.symm) (sub_ne_zero.mpr G.xy)
theorem dn : G.d ≠ 0 := div_ne_zero (sub_ne_zero.mpr G.xz) (sub_ne_zero.mpr G.xy)

def Hlin : Pt →ₗ[ℝ] Pt where
  toFun p := (G.a*wedge G.v p,G.b*wedge G.u p)
  map_add' p q := by ext <;> simp [wedge] <;> ring
  map_smul' r p := by ext <;> simp [wedge] <;> ring

def Jlin : Pt →ₗ[ℝ] Pt where
  toFun p := (G.c*test G.x p,G.d*test G.y p)
  map_add' p q := by ext <;> simp [test] <;> ring
  map_smul' r p := by ext <;> simp [test] <;> ring

def H : Pt ≃L[ℝ] Pt :=
  (LinearEquiv.ofInjectiveEndo G.Hlin (by
    intro p q e
    have a := mul_left_cancel₀ G.an (show G.a*wedge G.v p=G.a*wedge G.v q from congrArg Prod.fst e)
    have b := mul_left_cancel₀ G.bn (show G.b*wedge G.u p=G.b*wedge G.u q from congrArg Prod.snd e)
    apply Prod.ext
    · apply mul_left_cancel₀ G.vu
      unfold wedge at a b ⊢
      linear_combination G.u.1*a-G.v.1*b
    apply mul_left_cancel₀ G.vu
    unfold wedge at a b ⊢
    linear_combination G.u.2*a-G.v.2*b)).toContinuousLinearEquiv

def J : Pt ≃L[ℝ] Pt :=
  (LinearEquiv.ofInjectiveEndo G.Jlin (by
    intro p q e
    have a := mul_left_cancel₀ G.cn (show G.c*test G.x p=G.c*test G.x q from congrArg Prod.fst e)
    have b := mul_left_cancel₀ G.dn (show G.d*test G.y p=G.d*test G.y q from congrArg Prod.snd e)
    have e₁ : p.1=q.1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr G.xy)
      unfold test at a b
      linear_combination a-b
    unfold test at a
    rw [e₁] at a
    exact Prod.ext e₁ (add_left_cancel a))).toContinuousLinearEquiv

theorem hf (p) : (G.H p).1=G.a*wedge G.v p := rfl
theorem hs (p) : (G.H p).2=G.b*wedge G.u p := rfl
theorem jf (p) : (G.J p).1=G.c*test G.x p := rfl
theorem js (p) : (G.J p).2=G.d*test G.y p := rfl
theorem hsum (p) : (G.H p).1+(G.H p).2=wedge G.k p := by
  rw [G.hf,G.hs,a,b]
  have e := G.vu
  field_simp
  unfold wedge
  ring
theorem jsum (p) : (G.J p).1+(G.J p).2=test G.z p := by
  rw [G.jf,G.js,c,d]
  have e := sub_ne_zero.mpr G.xy
  field_simp
  unfold test
  ring
theorem lead : (G.H G.k).1 ≠ 0 := mul_ne_zero G.an G.vk
theorem trail : (G.H G.k).2 = -(G.H G.k).1 := by
  have h := G.hsum G.k
  unfold wedge at h
  linarith
theorem kn : G.k ≠ 0 := by
  intro e
  apply G.vk
  simp [wedge,e]

def height (r : ℝ) := ‖G.plus r-o‖+‖G.minus r-o‖

theorem small : Tendsto G.height (𝓝[>] 0) (𝓝 0) := by
  unfold height
  simpa using ((G.sp.sub_const o).norm.add (G.sm.sub_const o).norm)
theorem positive : ∀ᶠ r in 𝓝[>] 0, 0 < G.height r := by
  have hn := (show Tendsto (fun r : ℝ => r⁻¹ • (Φ (G.plus r)-w)) (𝓝[>] 0) (𝓝 G.k) from G.go).eventually (eventually_ne_nhds G.kn)
  filter_upwards [hn] with r h
  have ne : G.plus r ≠ o := fun e => h (by rw [e,G.base,sub_self,smul_zero])
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) (norm_nonneg _)
end Guides

variable {A : Type} [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (D : Cloud A)

noncomputable def trio (i j k : D.Shot)
    (j0 : D.point j.val = D.point i.val) (k0 : D.point k.val=D.point i.val)
    (xy : D.x i.val.1 ≠ D.x j.val.1) (xz : D.x i.val.1 ≠ D.x k.val.1)
    (yz : D.x j.val.1 ≠ D.x k.val.1)
    (vu : wedge (D.tangent i.val) (D.tangent j.val) ≠ 0)
    (ku : wedge (D.tangent k.val) (D.tangent j.val) ≠ 0)
    (vk : wedge (D.tangent i.val) (D.tangent k.val) ≠ 0)
    (reach : Reaches D.probe D.logbook (D.rank (D.point i.val))) :
    Guides D.rank (D.rank (D.point i.val)) (D.point i.val) := by
  let a := k.val.1
  let t := D.quant k.val
  let F (u : ℝ) := move (D.x a) (D.y a) (D.select a u)
  have h : ContinuousAt F t := by
    have b : ContinuousAt (D.select a) t := k.property.2.2.1
    exact b.prodMk (continuousAt_const.sub (b.mul continuousAt_const))
  have o : F t = D.point i.val := by
    dsimp only [F,t,a]
    rw [k.property.2.1]
    exact k0
  have f0 : D.sweep.path (a,t) = D.rank (D.point i.val) := (D.rank_params _).symm.trans (congrArg _ k0)
  have pt : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have nt : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using pt.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact neg_neg_of_pos (show 0<r from hr)
  have pp : Tendsto (fun r : ℝ => t+r) (𝓝[>] 0) (𝓝 t) := by simpa using pt.const_add t
  have mm : Tendsto (fun r : ℝ => t+ -r) (𝓝[>] 0) (𝓝 t) := by simpa using pt.neg.const_add t
  have ok : t ∈ Ioo (0:ℝ) 1 := k.property.1
  have hd : HasDerivAt (fun s => D.sweep.path (a,s)) (D.tangent k.val) t :=
    k.property.2.2.2.2
  refine ⟨D.tangent i.val,D.tangent j.val,D.tangent k.val,_,_,_,xy,yz,xz,vu,ku,vk,
    compare_shot i rfl reach,compare_shot j (congrArg D.rank j0) reach,
    compare_shot k (congrArg D.rank k0) reach,rfl,?_,
    fun r => F (t+r),fun r => F (t+ -r),?_,?_,o ▸ h.tendsto.comp pp,o ▸ h.tendsto.comp mm⟩
  · intro z
    obtain ⟨j,hj,_⟩ := reach i rfl z
    exact ⟨fun r => D.point (j r).val,hj⟩
  · refine hd.tendsto_slope_zero_right.congr' ?_
    filter_upwards [pp.eventually (isOpen_Ioo.mem_nhds ok)] with r hr
    rw [show D.rank (F (t+r)) = _ from (D.line a).2 _ hr,f0]
  · refine (hd.tendsto_slope_zero_left.comp nt).neg.congr' ?_
    filter_upwards [mm.eventually (isOpen_Ioo.mem_nhds ok)] with r hr
    simp only [Function.comp_apply,show D.rank (F (t+ -r)) = _
      from (D.line a).2 _ hr,f0,inv_neg,neg_smul,neg_neg]

theorem ae_through {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Pt} (hf : Measurable f)
    {P : Pt → Prop} (h : ∀ᵐ i ∂μ, P (f i)) : ∀ᵐ z ∂μ.map f, P z := by
  filter_upwards [witnesses μ hf h] with z hz
  obtain ⟨i,hi,rfl⟩ := hz
  exact hi

end
end Rect101.Shift.Cut.Sight.Cloud
