import ApertureFrameDefs101
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Erdős 101 — planar ranks, transverse graphs and concentration
Human direction by @soyo174. Mathematical development and Lean formalization by OpenAI AI agents.
This file proves special cases. The unrestricted geometric problem is not resolved here.
-/

/- CapAnchorForms101 -/
section
namespace CapAnchorForms101
open CapAD101 CapBall101 CapVal101
noncomputable section
open Classical
set_option autoImplicit false
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] {s : List V} {E : List (Quad V)} {X : V → U} {f g : U →ₗ[F] F}
/-- Choose one functional avoiding the specified finite nonzero list. -/
theorem avoid (F : Type) [Field F] [Infinite F] [Module F U] (l : List U) :
    ∃ f : U →ₗ[F] F, ∀ u ∈ l, u ≠ 0 → f u ≠ 0 := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨g,hg⟩ := ih
    by_cases hx : x = 0
    · exact ⟨g,by
        intro u hu hn
        exact hg u ((List.mem_cons.mp hu).resolve_left (fun h => hn (h.trans hx))) hn⟩
    obtain ⟨h,hh⟩ := Module.Projective.exists_dual_ne_zero F hx
    let bad : U → F := fun u => -g u / h u
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((x::l).map bad).toFinset
    refine ⟨g+t • h,?_⟩
    intro u hu hn hz
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hz
    by_cases hv : h u = 0
    · rw [hv,mul_zero,add_zero] at hz
      exact hg u ((List.mem_cons.mp hu).resolve_left (fun he => hh (he ▸ hv))) hn hz
    have he : bad u = t := (div_eq_iff hv).mpr (neg_eq_of_add_eq_zero_right hz)
    exact ht (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hu,he⟩))
end
end CapAnchorForms101
end

/- CapVariation101 -/
section
namespace CapVariation101
open KaehlerDifferential
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {k A F ι : Type} [Field k] [CommRing A] [Field F] [Algebra k F]
theorem extend [Algebra k A] [Algebra A F] [IsScalarTower k A F] [Algebra.FormallyEtale A F]
    (δ : Derivation k A F) : ∃ D' : Derivation k F F, ∀ a : A, D' (algebraMap A F a)=δ a := by
  let e := tensorKaehlerEquivOfFormallyEtale k A F
  let l := δ.liftKaehlerDifferential.liftBaseChange F
  refine ⟨(l.comp e.symm.toLinearMap).compDer (D k F),fun a => ?_⟩
  change l (e.symm (D k F (algebraMap A F a)))=δ a
  unfold e l
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,
    one_smul]
  exact Derivation.congr_fun δ.liftKaehlerDifferential_comp a
theorem move [Algebra k A] [Algebra A F] [IsScalarTower k A F] [Algebra.FormallyEtale A F]
    {B : Type} [CommRing B] [Algebra k B] (e : B ≃ₐ[k] A) (δ : Derivation k B B) :
    ∃ D' : Derivation k F F, ∀ b : B, D' (algebraMap A F (e b))=algebraMap A F (e (δ b)) := by
  let r := IsScalarTower.toAlgHom k A F
  let l := r.toLinearMap.comp (e.toLinearMap.comp (δ.toLinearMap.comp e.symm.toLinearMap))
  let d : Derivation k A F :=
    { toLinearMap := l
      map_one_eq_zero' := by
        change r (e (δ (e.symm 1)))=0
        simp
      leibniz' := by
        intro x y
        change r (e (δ (e.symm (x*y))))=x • r (e (δ (e.symm y))) + y • r (e (δ (e.symm x)))
        simp [Derivation.leibniz,Algebra.smul_def,r] }
  obtain ⟨D',h⟩ := extend d
  refine ⟨D',fun b => ?_⟩
  rw [h]
  change r (e (δ (e.symm (e b))))=_
  rw [e.symm_apply_apply]
  rfl
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem axes [CharZero k] {x : ι → F} (hx : AlgebraicIndependent k x) (j : ι) :
    ∃ D' : Derivation k F F, ∀ i, D' (x i) = if x i=x j then 1 else 0 := by
  obtain ⟨s,hs,hb⟩:=exists_isTranscendenceBasis_superset hx.to_subtype_range
  let b : s→F := Subtype.val
  let a : s := ⟨x j,hs (Set.mem_range_self j)⟩
  let R := Algebra.adjoin k (Set.range b)
  let S := IntermediateField.adjoin k (Set.range b)
  have : Algebra.IsAlgebraic S F := hb.isAlgebraic_field
  have : Algebra.FormallyEtale S F := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.comp R S F
  obtain ⟨δ,h⟩ := move (F:=F) hb.1.aevalEquiv (MvPolynomial.pderiv a)
  refine ⟨δ,fun i => ?_⟩
  let c : s := ⟨x i,hs (Set.mem_range_self i)⟩
  have t := h (MvPolynomial.X c)
  rw [hb.1.algebraMap_aevalEquiv,MvPolynomial.aeval_X,MvPolynomial.pderiv_X] at t
  simpa [a,c,Subtype.ext_iff,Pi.single_apply,apply_ite] using t
end
end CapVariation101
end

/- CapFlex101 -/
section
namespace CapFlex101
open Filter MvPolynomial CapVariation101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {α β ι : Type}
abbrev Limit {S : Type} (u : Ultrafilter S) := Germ (u:Filter S) ℝ
def g {S : Type} (u : Ultrafilter S) (x : S→ℝ) : Limit u := x
variable (u : Ultrafilter β) (a:β→α)
def ground : Subfield (Limit u) where
  carrier := {z | ∃x:α→ℝ,g u (x ∘ a)=z}
  mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,rfl⟩
  one_mem' := ⟨fun _ => 1,rfl⟩
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x+y,rfl⟩
  zero_mem' := ⟨fun _ => 0,rfl⟩
  neg_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨-x,rfl⟩
  inv_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨x⁻¹,rfl⟩
def values (x:β→ι→ℝ) (j:ι) : Limit u := g u (fun b => x b j)
theorem represent (f : MvPolynomial ι (ground u a)) :
    ∃n:ℕ,∃r:α→MvPolynomial ι ℝ,(∀s,(r s).totalDegree≤n) ∧
      ∀x:β→ι→ℝ,aeval (values u x) f = g u (fun b => eval (x b) (r (a b))) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨h,hh⟩ := c.property
    refine ⟨0,fun s=>C (h s),fun _=>by simp,fun x=>?_⟩
    rw [aeval_C]
    change c.val=_
    simp only [eval_C]
    exact hh.symm
  | add f h ih jh =>
    obtain ⟨m,r,hm,hr⟩:=ih
    obtain ⟨n,s,hn,hs⟩:=jh
    refine ⟨max m n,r+s,fun i=>?_,fun x=>?_⟩
    · exact (totalDegree_add _ _).trans (max_le_max (hm i) (hn i))
    · simp only [map_add,Pi.add_apply,hr,hs]
      rfl
  | mul_X f i ih =>
    obtain ⟨m,r,hm,hr⟩:=ih
    refine ⟨m+1,fun j=>r j*X i,fun j=>?_,fun x=>?_⟩
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hm j) (by simp))
    · simp only [map_mul,hr,aeval_X,eval_X]
      rfl
def Covered (x : β→ι→ℝ) : Prop :=
  ∃n:ℕ,∀p:α,∃f:MvPolynomial ι ℝ,f≠0 ∧ f.totalDegree≤n ∧
    ∀b:β,a b=p → eval (x b) f=0
def Avoids (x : β→ι→ℝ) : Prop :=
  ∀ (n:ℕ) (r:α→MvPolynomial ι ℝ), (∀p,(r p).totalDegree≤n) →
    ∀ᶠ b in (u:Filter β), r (a b)≠0 → eval (x b) (r (a b))≠0
open scoped Filter in
theorem avoid (x : β→ι→ℝ) (h : ¬Covered a x) :
    ∃ U:Ultrafilter β,Avoids U a x := by
  let T := {r:α→MvPolynomial ι ℝ // ∃n:ℕ,∀p,r p≠0 ∧ (r p).totalDegree≤n}
  let L := fun t : T => 𝓟 {b | eval (x b) (t.val (a b))≠0}
  have : Nonempty T := ⟨⟨fun _=>1,0,fun _=>by simp⟩⟩
  have hd : Directed (· ≥ ·) L := by
    intro r s
    obtain ⟨m,hm⟩ := r.property
    obtain ⟨n,hn⟩ := s.property
    refine ⟨⟨r.val*s.val,m+n,fun p=>⟨mul_ne_zero (hm p).1 (hn p).1,
      (totalDegree_mul _ _).trans (Nat.add_le_add (hm p).2 (hn p).2)⟩⟩,?_,?_⟩
    · apply principal_mono.mpr
      intro b h
      exact left_ne_zero_of_mul (by simpa only [Set.mem_ofPred_eq,Pi.mul_apply,map_mul] using h)
    · apply principal_mono.mpr
      intro b h
      exact right_ne_zero_of_mul (by simpa only [Set.mem_ofPred_eq,Pi.mul_apply,map_mul] using h)
  have hb : ∀ t:T, (L t).NeBot := by
    intro t
    obtain ⟨m,hm⟩ := t.property
    apply principal_neBot_iff.mpr
    by_contra! ht
    apply h
    refine ⟨m,fun p=>⟨t.val p,(hm p).1,(hm p).2,?_⟩⟩
    intro b e
    subst p
    by_contra hh
    exact Set.notMem_empty b (ht ▸ show b ∈ {l| eval (x l) (t.val (a l))≠0} from hh)
  have := iInf_neBot_of_directed' hd hb
  obtain ⟨U,hU⟩:=Ultrafilter.exists_le (iInf L)
  refine ⟨U,?_⟩
  intro n r hr
  let t : T := ⟨fun p=>if r p=0 then 1 else r p,n,fun p=>by
    dsimp only
    split
    · simp
    · exact ⟨by assumption,hr p⟩⟩
  have hv : ∀ᶠ b in (U:Filter β),eval (x b) (t.val (a b))≠0 :=
    (hU.trans (iInf_le L t)) (mem_principal_self _)
  filter_upwards [hv] with b hb hn
  simpa [t,hn] using hb
theorem free (x : β→ι→ℝ) (h : Avoids u a x) :
    AlgebraicIndependent (ground u a) (values u x) := by
  suffices hz : ∀f:MvPolynomial ι (ground u a),aeval (values u x) f=0 → f=0 by
    intro f g he
    exact sub_eq_zero.mp (hz _ (by rw [map_sub,he,sub_self]))
  intro f hf
  obtain ⟨n,r,hn,hr⟩:=represent u a f
  rw [hr] at hf
  have zero : ∀ᶠ b in (u:Filter β),r (a b)=0 := by
    have h₁ : ∀ᶠ b in (u:Filter β),eval (x b) (r (a b))=0 := Germ.coe_eq.mp hf
    filter_upwards [h₁,h n r hn] with b hb he
    exact by_contra (fun h'=>he h' hb)
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  choose z hz using fun i => (y i).property
  let w : β→ι→ℝ := fun b i=>z i (a b)
  have hw : values u w = (algebraMap (ground u a) (Limit u)) ∘ y := funext hz
  have he := hr w
  rw [hw,aeval_algebraMap_apply,aeval_eq_eval] at he
  have hy : g u (fun b=>eval (w b) (r (a b)))=0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [zero] with b hb
    rw [hb,map_zero]
  exact (map_eq_zero_iff _ (algebraMap (ground u a) (Limit u)).injective).mp (he.trans hy)
abbrev Motion := Derivation (ground u a) (Limit u) (Limit u)
theorem fixed (δ : Motion u a) (r : α→ℝ) :
    δ (g u (fun b=>r (a b)))=0 :=
  δ.map_algebraMap ⟨g u (r ∘ a),r,rfl⟩
theorem cover (x : β→ι→ℝ)
    (h:∀ U:Ultrafilter β, (∀ j:ι,∃δ:Motion U a,∀i,δ (values U x i)=if i=j then 1 else 0) →
      False) : Covered a x := by
  by_contra hc
  obtain ⟨U,hu⟩:=avoid a x hc
  have f:=free U a x hu
  apply h U
  intro j
  obtain ⟨δ,hδ⟩:=axes f j
  exact ⟨δ,fun i=>by simpa [f.injective.eq_iff] using hδ i⟩
def Bounded (x : β→ℝ) : Prop :=
  ∃n:ℕ,∀p:α,∃s:Finset ℝ,s.card≤n ∧ ∀b:β,a b=p → x b∈s
theorem bound (x : β→ℝ)
    (h:∀ U:Ultrafilter β,∀δ:Motion U a,δ (g U x)=1 → False) : Bounded a x := by
  have hc := cover a (fun b (_:Unit)=>x b) (by
    intro U hu
    obtain ⟨δ,hδ⟩:=hu ()
    exact h U δ (by simpa [values] using hδ ()))
  obtain ⟨n,hn⟩:=hc
  refine ⟨n,fun p => ?_⟩
  obtain ⟨f,nz,hf,hz⟩ := hn p
  let r := uniqueAlgEquiv ℝ Unit f
  have hr : r ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℝ Unit).injective).mpr nz
  have deg : r.natDegree≤n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [show r=uniqueAlgEquiv ℝ Unit f from rfl,coeff_uniqueAlgEquiv]
    by_contra hh
    have h' := le_degreeOf_of_mem_support () (mem_support_iff.mpr hh)
    apply (not_le.mpr hN)
    simpa using h'.trans ((degreeOf_le_totalDegree _ _).trans hf)
  refine ⟨r.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' r).trans deg),?_⟩
  intro b e
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hr]
  exact (eval₂_uniqueAlgEquiv (R:=ℝ) (a:=fun _:Unit=>x b) (φ:=RingHom.id ℝ) (f:=f)).trans
    (hz b e)
end
end CapFlex101
end

/- CapImplicit101 -/
section
namespace CapImplicit101
open CapFlex101 Filter MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {α β : Type} {d : ℕ}
abbrev Poly := MvPolynomial Bool ℝ
def atXY {K:Type} (x y:K) : Bool→K := fun j => if j then y else x
def ev (p:Poly) (x y:ℝ) := eval (atXY x y) p
variable {a:β→α} {u:Ultrafilter β}
theorem support_bound (d:ℕ) :
    ∃ S:Finset (Bool →₀ ℕ),∀p:Poly,p.totalDegree≤d → p.support⊆S := by
  let ex : (Bool→Fin (d+1))→(Bool→₀ℕ) := fun w=>
    Finsupp.equivFunOnFinite.symm (fun i=>(w i).val)
  refine ⟨Finset.univ.image ex,?_⟩
  intro p hp s hs
  have h (i:Bool) : s i<d+1 :=
    Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i hs).trans
      ((degreeOf_le_totalDegree p i).trans hp))
  refine Finset.mem_image.mpr ⟨fun i=>⟨s i,h i⟩,Finset.mem_univ _,?_⟩
  exact Finsupp.ext fun _=>rfl
theorem package (p:α→Poly) (hp:∀i,(p i).totalDegree≤d) :
    ∃P : MvPolynomial Bool (α→ℝ),∀i,MvPolynomial.map (Pi.evalRingHom _ i) P=p i := by
  obtain ⟨S,h⟩:=support_bound d
  refine ⟨∑t∈S,monomial t (fun i=>coeff t (p i)),fun i=>?_⟩
  rw [map_sum]
  simp only [map_monomial,Pi.evalRingHom_apply]
  refine Eq.trans ?_ (as_sum (p i)).symm
  have hi:=h (p i) (hp i)
  exact (Finset.sum_subset hi (fun t _ ht=>by simp [notMem_support_iff.mp ht])).symm
def out (u:Ultrafilter β) (a:β→α) (x y:β→ℝ)
    (p:MvPolynomial Bool (α→ℝ)) : Limit u :=
  g u (fun b=>ev (MvPolynomial.map (Pi.evalRingHom _ (a b)) p) (x b) (y b))
theorem chain (δ:Motion u a) (x y:β→ℝ) (p:MvPolynomial Bool (α→ℝ)) :
    δ (out u a x y p) =
      out u a x y (pderiv false p) * δ (g u x) + out u a x y (pderiv true p) * δ (g u y) := by
  have add (r s:MvPolynomial Bool (α→ℝ)) :
      out u a x y (r+s) = out u a x y r + out u a x y s := by
    simp only [out,ev,map_add]
    rfl
  have mul (r s:MvPolynomial Bool (α→ℝ)) :
      out u a x y (r*s) = out u a x y r * out u a x y s := by
    simp only [out,ev,map_mul]
    rfl
  have o : out u a x y 1=1 := by simp only [out,ev,map_one];rfl
  have z : out u a x y 0=0 := by simp only [out,ev,map_zero];rfl
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C,pderiv_C,z,zero_mul,zero_mul,add_zero]
    simp only [out,ev,map_C,eval_C,Pi.evalRingHom_apply]
    exact fixed u a δ c
  | add r s hr hs =>
    rw [add,map_add,map_add,map_add,add,add,hr,hs]
    ring
  | mul_X r i hr =>
    rw [mul,Derivation.leibniz,pderiv_mul,pderiv_mul,add,add,mul,mul,mul,mul,hr]
    have hx : out u a x y (X false) = g u x := by simp only [out,ev,map_X,eval_X];rfl
    have hy : out u a x y (X true) = g u y := by simp only [out,ev,map_X,eval_X];rfl
    cases i <;> simp [pderiv_X,hx,hy,z,o] <;> ring
structure Jet (F:Type) where
  x : F
  y : F
  u : F
  v : F
variable {K F : Type} [Field K] [Field F] [Algebra K F]
def Travels (δ:Derivation K F F) (j:Jet F) :=
  δ j.y = j.u * δ j.x ∧ δ j.u = j.v * δ j.x ∧ (δ j.x=0 → δ j.v=0)
def Regular (p:Poly) (j:Jet ℝ) : Prop :=
  let f := fun q => ev q j.x j.y
  f p=0 ∧ f (pderiv true p)≠0 ∧
    f (pderiv false p) + f (pderiv true p)*j.u=0 ∧
    f (pderiv false (pderiv false p)) + f (pderiv true (pderiv false p))*j.u +
    (f (pderiv false (pderiv true p)) + f (pderiv true (pderiv true p))*j.u)*j.u +
    f (pderiv true p)*j.v=0
def liftJet (u:Ultrafilter β) (j:β→Jet ℝ) : Jet (Limit u) :=
  ⟨g u (fun b=>(j b).x),g u (fun b=>(j b).y),
   g u (fun b=>(j b).u),g u (fun b=>(j b).v)⟩
theorem same {r s:β→ℝ} (h:∀b,r b=s b) : g u r=g u s := congrArg (g u) (funext h)
theorem diff {r s:β→ℝ} (h:∀b,r b≠s b) : g u r≠g u s := by
  intro eq
  obtain ⟨b,hb⟩:=(show ∀ᶠ b in (u:Filter β),r b=s b from Germ.coe_eq.mp eq).exists
  exact h b hb
theorem jet_eq {j:β→Jet ℝ} {p:α→Poly} {P:MvPolynomial Bool (α→ℝ)}
    (h:∀i,MvPolynomial.map (Pi.evalRingHom _ i) P=p i)
    (hj:∀b,Regular (p (a b)) (j b)) :
    let f := out u a (fun b=>(j b).x) (fun b=>(j b).y)
    let t := liftJet u j
    f P=0 ∧ f (pderiv true P)≠0 ∧
      f (pderiv false P) + f (pderiv true P)*t.u=0 ∧
      f (pderiv false (pderiv false P)) + f (pderiv true (pderiv false P))*t.u +
      (f (pderiv false (pderiv true P)) + f (pderiv true (pderiv true P))*t.u)*t.u +
      f (pderiv true P)*t.v=0 := by
  have l := fun b=>hj b
  simp only [Regular,←h,pderiv_map] at l
  exact ⟨same (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).1),
    diff (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).2.1),
    same (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).2.2.1),
    same (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).2.2.2)⟩
theorem travels (δ:Motion u a) (j:β→Jet ℝ) (p:α→Poly)
    (deg:∀t,(p t).totalDegree≤d) (hj:∀b,Regular (p (a b)) (j b)) :
    Travels δ (liftJet u j) := by
  obtain ⟨P,hP⟩ := package p deg
  let f := out u a (fun b=>(j b).x) (fun b=>(j b).y)
  let t := liftJet u j
  obtain ⟨h,hy,h₁,h₂⟩ := jet_eq (u:=u) hP hj
  change f P=0 at h
  change f (pderiv true P)≠0 at hy
  change f (pderiv false P) + f (pderiv true P)*t.u=0 at h₁
  change f (pderiv false (pderiv false P)) + f (pderiv true (pderiv false P))*t.u +
      (f (pderiv false (pderiv true P)) + f (pderiv true (pderiv true P))*t.u)*t.u +
      f (pderiv true P)*t.v=0 at h₂
  have dn (r:MvPolynomial Bool (α→ℝ)) :
      δ (f r) = f (pderiv false r)*δ t.x + f (pderiv true r)*δ t.y :=
    chain δ _ _ _
  have dy : δ t.y=t.u*δ t.x := by
    have dh:=congrArg δ h
    rw [map_zero,dn] at dh
    apply mul_left_cancel₀ hy
    linear_combination dh - δ t.x*h₁
  have du : δ t.u=t.v*δ t.x := by
    have dh:=congrArg δ h₁
    rw [map_zero,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dn,dn,dy] at dh
    apply mul_left_cancel₀ hy
    linear_combination dh - δ t.x*h₂
  refine ⟨dy,du,?_⟩
  intro dx
  change δ t.x=0 at dx
  have dz (r:MvPolynomial Bool (α→ℝ)) : δ (f r)=0 := by
    rw [dn,dy,dx];ring
  have dh:=congrArg δ h₂
  simp only [map_zero,map_add,Derivation.leibniz,smul_eq_mul,dz,du,dx,mul_zero,zero_add,
    add_zero] at dh
  exact (mul_eq_zero.mp dh).resolve_left hy
end
end CapImplicit101
end

