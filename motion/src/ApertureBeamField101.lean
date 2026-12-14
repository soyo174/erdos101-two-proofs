import ApertureBeamExit101
import Mathlib.NumberTheory.Height.NumberField
/- Translate the small prime-field dependence certificate into the actual real algebraic number field. -/
namespace Aperture101.Motion.Beacon
open Trace Drift
open NumberField
noncomputable section
variable {l:List ℝ} {x y:ℝ}
set_option maxHeartbeats 1000000

namespace Number
open Classical Polynomial

theorem ground_rat (h:Ground ℝ x):∃q:ℚ,algebraMap ℚ ℝ q=x:=by
  let B:ℝ→Prop:=fun y=>∃q:ℚ,algebraMap ℚ ℝ q=y
  have s:Base B:=by
    refine ⟨⟨0,map_zero _⟩,⟨1,map_one _⟩,?_,?_,?_⟩
    · rintro _ _ ⟨q,rfl⟩ ⟨r,rfl⟩;exact ⟨q-r,map_sub _ _ _⟩
    · rintro _ _ ⟨q,rfl⟩ ⟨r,rfl⟩;exact ⟨q*r,map_mul _ _ _⟩
    rintro _ ⟨q,rfl⟩ _
    exact ⟨q⁻¹,map_inv₀ _ _⟩
  exact h B s (by intro _ a;contradiction) (by simp)

theorem written {n:ℕ} (h:Trace.Span (Ground ℝ) (powers x n) y):
    ∃p:ℚ[X],p.degree<(n:WithBot ℕ) ∧ aeval x p=y:=by
  induction h with
  | zero=>exact ⟨0,by simp,by simp⟩
  | use e=>
    obtain ⟨k,r,rfl⟩:=powers_in.mp e
    exact ⟨X^k,by rw [degree_X_pow];exact WithBot.coe_lt_coe.mpr r,aeval_X_pow _⟩
  | sub _ _ h j=>
    obtain ⟨p,a,rfl⟩:=h
    obtain ⟨q,b,rfl⟩:=j
    exact ⟨p-q,(degree_sub_le p q).trans_lt (max_lt a b),map_sub _ _ _⟩
  | smul g _ h=>
    obtain ⟨p,a,rfl⟩:=h
    obtain ⟨q,rfl⟩:=ground_rat g
    refine ⟨C q*p,?_,by rw [map_mul,aeval_C]⟩
    by_cases m:q=0
    · simp [m]
    rw [degree_C_mul m];exact a

theorem integer (h:Algebraic ℝ x):IsIntegral ℚ x:=by
  obtain ⟨n,a⟩:=h
  obtain ⟨p,d,k⟩:=written a
  apply IsAlgebraic.isIntegral
  refine ⟨X^n-p,sub_ne_zero.mpr ?_,by rw [map_sub,aeval_X_pow,k,sub_self]⟩
  intro e
  rw [←e,degree_X_pow] at d
  exact lt_irrefl _ d

def land (l:List ℝ) := IntermediateField.adjoin ℚ {x:ℝ | x∈l}

theorem contained (h:Home l x):x∈land l:=by
  have a:Base (fun x=>x∈land l):=
    ⟨(land l).zero_mem,(land l).one_mem,fun {_ _}=> (land l).sub_mem,
      fun {_ _}=>(land l).mul_mem,fun y _=>(land l).inv_mem y⟩
  apply h _ a
  · intro x k
    obtain ⟨r,rfl⟩:=ground_rat k
    exact (land l).algebraMap_mem r
  intro y k
  exact IntermediateField.subset_adjoin ℚ {x:ℝ|x∈l} k

theorem numbered (a:∀x∈l,Algebraic ℝ x):NumberField (land l):=by
  have : Finite {x:ℝ | x∈l}:=Set.finite_coe_iff.mpr (List.finite_toSet l)
  have : FiniteDimensional ℚ (land l):=IntermediateField.finiteDimensional_adjoin
    (S:={x:ℝ | x∈l}) (fun _ k=>integer (a _ k))
  exact {}


def pick (l:List ℝ) (x:ℝ):land l := if h:Home l x then ⟨x,contained h⟩ else 0

theorem put (h:Home l x): (pick l x:ℝ)=x:=by simp [pick,h]

theorem pick_ne (h:Home l x) (m:x≠0):pick l x≠0:=by
  intro e
  have k:=put h
  rw [e] at k
  exact m k.symm

theorem pick_zero (l:List ℝ):pick l 0=0:=
  Subtype.ext (put (basisHome l).zero)

theorem pick_one (l:List ℝ):pick l 1=1:=
  Subtype.ext (put (basisHome l).one)

theorem pick_add (h:Home l x) (k:Home l y):pick l (x+y)=pick l x+pick l y:=by
  apply Subtype.ext
  change (pick l (x+y):ℝ)=(pick l x:ℝ)+(pick l y:ℝ)
  rw [put ((basisHome l).add h k),put h,put k]

theorem pick_mul (h:Home l x) (k:Home l y):pick l (x*y)=pick l x*pick l y:=by
  apply Subtype.ext
  change (pick l (x*y):ℝ)=(pick l x:ℝ)*(pick l y:ℝ)
  rw [put ((basisHome l).mul h k),put h,put k]

theorem pick_inv (h:Home l x) (m:x≠0):pick l (x⁻¹)=(pick l x)⁻¹:=by
  apply Subtype.ext
  change (pick l (x⁻¹):ℝ)=(pick l x:ℝ)⁻¹
  rw [put ((basisHome l).inv h m),put h]
end Number

end
end Aperture101.Motion.Beacon
