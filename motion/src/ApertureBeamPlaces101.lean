import ApertureBeamField101
import Mathlib.NumberTheory.Height.NumberField
/- Realize the local logarithmic tests and the exceptional finite places in the generated number field. -/
namespace Aperture101.Motion.Beacon
open Trace Drift
open NumberField
noncomputable section
variable {l:List ℝ} {x y:ℝ}
set_option maxHeartbeats 1000000

namespace Number
open Classical Polynomial

def dial (v:AbsoluteValue (land l) ℝ):Dial (Home l) where
  read:=fun x=>Real.log (v (pick l x))
  cost:=Real.log 2
  cp:=Real.log_nonneg (by norm_num)
  mult:=by
    intro x y a b n m
    rw [pick_mul a b,map_mul, Real.log_mul (v.pos (pick_ne a n)).ne' (v.pos (pick_ne b m)).ne']
  tri:=by
    intro x y h a b n m p d g
    have k:0<v (pick l (x+y)):=v.pos (pick_ne ((basisHome l).add a b) p)
    rw [Real.log_le_iff_le_exp (v.pos (pick_ne a n))] at d
    rw [Real.log_le_iff_le_exp (v.pos (pick_ne b m))] at g
    rw [Real.log_le_iff_le_exp k,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),
      pick_add a b,mul_two]
    exact (v.add_le _ _).trans (add_le_add d g)

variable [NumberField (land l)]

def orderRing (v:FinitePlace (land l)) (y:ℝ):Prop:=Home l y ∧ v (pick l y)≤1

theorem ringPlace (v:FinitePlace (land l)):PlaceOn (Home l) (orderRing v):=by
  refine ⟨fun _ h=>h.1,⟨(basisHome l).zero,?_⟩,⟨(basisHome l).one,?_⟩,?_,?_,?_⟩
  · simp [pick_zero]
  · simp [pick_one]
  · rintro x y ⟨a,b⟩ ⟨c,d⟩
    refine ⟨(basisHome l).add a c,?_⟩
    rw [pick_add a c]
    exact (v.add_le _ _).trans (max_le b d)
  · rintro x y ⟨a,b⟩ ⟨c,d⟩
    refine ⟨(basisHome l).mul a c,?_⟩
    rw [pick_mul a c,FinitePlace.coe_apply,map_mul]
    exact mul_le_one₀ b (v.val.nonneg _) d
  intro x a
  by_cases k:v (pick l x)≤1
  · exact .inl ⟨a,k⟩
  have n:x≠0:=by intro e;subst x;simp [pick_zero] at k
  right
  refine ⟨(basisHome l).inv a n,?_⟩
  rw [pick_inv a n,FinitePlace.coe_apply,map_inv₀]
  exact inv_le_one_of_one_le₀ (le_of_not_ge k)

theorem bad_finite (l:List ℝ) [NumberField (land l)]:
    ∃F:Finset (FinitePlace (land l)),∀v∉F,Good (orderRing v) l:=by
  let A:Set ℝ:={x|x∈l ∧ x≠0}
  let B:ℝ→Set (FinitePlace (land l)):=fun x=>Function.mulSupport fun v=>v (pick l x)
  have f:A.Finite:=(List.finite_toSet l).subset fun _ h=>h.1
  have b:(⋃x∈A,B x).Finite:=f.biUnion fun x h=>
    FinitePlace.hasFiniteMulSupport (pick_ne (Gen.has (Ground ℝ) h.1) h.2)
  refine ⟨b.toFinset,?_⟩
  intro v m x a
  have d:Home l x:=Gen.has _ a
  by_cases p:x=0
  · subst x;exact ⟨(ringPlace v).zero,fun n=>(n rfl).elim⟩
  have t:v (pick l x)=1:=by
    by_contra h
    exact m (b.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨_,⟨a,p⟩,h⟩))
  refine ⟨⟨d,t.le⟩,fun _=>⟨(basisHome l).inv d p,?_⟩⟩
  rw [pick_inv d p,FinitePlace.coe_apply,map_inv₀,←FinitePlace.coe_apply,t,inv_one]

theorem local_bound (v:FinitePlace (land l)) (h:Good (orderRing v) l)
    (u:LocalUnit l x):Real.posLog (v (pick l x))=0:=by
  have q:=u.generated (ringPlace v) h
  rw [Real.posLog_eq_zero_iff,FinitePlace.coe_apply,abs_of_nonneg (v.val.nonneg _)]
  exact q.2.1.2


def recording (F:Finset (FinitePlace (land l))):KeysOf l:=
  ((Finset.univ:Finset (InfinitePlace (land l))).toList.map fun v=> dial v.val) ++
    F.toList.map fun v=>dial v.val

omit [NumberField (land l)] in
theorem displayed {A:ℝ} (v:AbsoluteValue (land l) ℝ) (h:Net.rad ((dial v).read x)≤A):
    Real.posLog (v (pick l x))≤A:=by
  change Net.rad (Real.log (v (pick l x)))≤A at h
  rw [Real.posLog_def]
  change max 0 (Real.log (v (pick l x)))≤A
  unfold Net.rad at h
  split at h <;> exact max_le (by linarith) (by linarith)

theorem bounded (F:Finset (FinitePlace (land l))) (g:∀v∉F,Good (orderRing v) l)
    {A:ℝ} (u:LocalUnit l x) (b:∀v∈recording F,Net.rad (v.read x)≤A):
    Height.logHeight₁ (pick l x) ≤
      (∑v:InfinitePlace (land l),(v.mult:ℝ)*A) + ∑_v∈F,A:=by
  rw [NumberField.logHeight₁_eq]
  refine add_le_add (Finset.sum_le_sum ?_) ?_
  · intro v m
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact displayed v.val (b _ (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨v,Finset.mem_toList.mpr m,rfl⟩))))
  have h:Function.support (fun v:FinitePlace (land l)=>Real.posLog (v (pick l x)))⊆↑F:=by
    intro v k
    by_contra z
    exact k (local_bound _ (g _ z) u)
  rw [finsum_eq_sum_of_support_subset _ h]
  apply Finset.sum_le_sum
  intro v m
  exact displayed v.val (b _ (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨v,Finset.mem_toList.mpr m,rfl⟩))))

theorem almanac (l:List ℝ) [NumberField (land l)]:∃J:KeysOf l,ProperBox J:=by
  obtain ⟨F,g⟩:=bad_finite l
  refine ⟨recording F,?_⟩
  intro A
  have h:=NumberField.finite_setOfPred_logHeight₁_le (land l)
    ((∑v:InfinitePlace (land l),(v.mult:ℝ)*A)+∑_v∈F,A)
  refine ⟨h.toFinset.toList.map (fun x:land l=>(x:ℝ)),?_⟩
  intro x u b
  exact List.mem_map.mpr ⟨pick l x,Finset.mem_toList.mpr
    (h.mem_toFinset.mpr (bounded _ g u b)),put u.1⟩

end Number

theorem real_arithmetic: Arithmetic ℝ:=by
  intro l h
  have :NumberField (Number.land l):=Number.numbered h
  exact Number.almanac l


end
end Aperture101.Motion.Beacon
