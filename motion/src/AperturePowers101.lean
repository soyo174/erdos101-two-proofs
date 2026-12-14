import ApertureExchange101
/- Monic elimination: a dependent element generates a finite subfield. -/
namespace Aperture101.Drift
open Lean.Grind Classical Trace
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {x y z u v a c : K} {b l r p q : List K}
  {S T U W : K→Prop} {d k m n : Nat}


def Gen (S : K→Prop) (b : List K) (x : K) :=
  ∀U : K→Prop, Base U → Below S U → (∀ y∈b, U y) → U x

theorem Gen.base (S : K→Prop) (b : List K) : Base (Gen S b) :=
  ⟨fun _ u _ _=>u.zero,fun _ u _ _=>u.one,
    fun {_ _} a c _ u s d=>u.sub (a _ u s d) (c _ u s d),
    fun {_ _} a c _ u s d=>u.mul (a _ u s d) (c _ u s d),
    fun {_} a e _ u s d=>u.inv (a _ u s d) e⟩

theorem Gen.sub (S : K→Prop) (b : List K) : Below S (Gen S b) :=
  fun _ a _ _ v _=>v a

theorem Gen.has (S : K→Prop) (h : x∈b) : Gen S b x := fun _ _ _ v=>v _ h

theorem Gen.into (u : Base U) (s : Below S U) (q : ∀ y∈b,U y) : Below (Gen S b) U :=
  fun _ a=>a _ u s q

theorem flat (s : Base S) (S' : ∀y∈l, S y) (a : Span T l z)
    (h : Below T S) : S z := by
  induction a with
  | zero => exact s.zero
  | use e => exact S' _ e
  | sub _ _ v w => exact s.sub v w
  | smul e _ v => exact s.mul (h e) v

theorem powers_in : y∈powers x n ↔ ∃k<n, y=x^k := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨k,h,h'⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨k,by omega,h'⟩
    · rintro ⟨k,h,rfl⟩
      by_cases eq : k=n
      · exact .inl (by rw [eq])
      · exact .inr ⟨_,by omega,rfl⟩

theorem span_empty (h : Span S [] x) : x=0 := by
  induction h with
  | zero => rfl
  | use e => simp at e
  | sub _ _ a b => grind
  | smul _ _ a => grind

theorem exponent_pos (h : Span S (powers x m) (x^m)) : 0<m := by
  cases m with
  | zero => have := span_empty h; rw [Semiring.pow_zero] at this;grind
  | succ m => omega

theorem pow_closed (h : Span S (powers x m) (x^m))
    (a : Span S (powers x m) y) : Span S (powers x m) (y*x) := by
  induction a with
  | zero => rw [Semiring.zero_mul];exact .zero
  | use e =>
    obtain ⟨j,p,rfl⟩ := powers_in.mp e
    rw [←Semiring.pow_succ]
    by_cases eq : j+1=m
    · rw [eq];exact h
    · exact .use (powers_in.mpr ⟨j+1,by omega,rfl⟩)
  | @sub v w _ _ a b =>
    rw [show (v-w)*x=v*x-w*x by grind];exact .sub a b
  | smul _ _ a => rw [Semiring.mul_assoc];exact .smul ‹_› a

theorem closed_prod (h : Span S (powers x m) (x^m))
    (a : Span S (powers x m) y) (b : Span S (powers x m) z) :
    Span S (powers x m) (y*z) := by
  have step (j:Nat) : Span S (powers x m) (y*x^j) := by
    induction j with
    | zero => simpa only [Semiring.pow_zero,Semiring.mul_one] using a
    | succ j ih => rw [Semiring.pow_succ,←Semiring.mul_assoc];exact pow_closed h ih
  induction b with
  | zero => rw [Semiring.mul_zero];exact .zero
  | use e => obtain ⟨j,_,rfl⟩ := powers_in.mp e;exact step j
  | @sub v w _ _ p q => rw [show y*(v-w)=y*v-y*w by grind];exact .sub p q
  | @smul v c t _ p => rw [show y*(c*v)=c*(y*v) by grind];exact .smul t p


theorem const_term (s : Base S) (h : Span S (powers x (n+1)) y) :
    ∃c, S c ∧ ∃u, Span S (powers x n) u ∧ y=c+x*u := by
  induction h with
  | zero => exact ⟨0,s.zero,0,.zero,by grind⟩
  | use e =>
    obtain ⟨j,k,rfl⟩ := powers_in.mp e
    cases j with
    | zero => exact ⟨1,s.one,0,.zero,by rw [Semiring.pow_zero];grind⟩
    | succ j => exact ⟨0,s.zero,x^j,.use (powers_in.mpr ⟨j,by omega,rfl⟩),
        by rw [Semiring.pow_succ];grind⟩
  | sub _ _ a b =>
    obtain ⟨c,hc,u,hu,p⟩ := a
    obtain ⟨d,hd,v,hv,q⟩ := b
    exact ⟨c-d,s.sub hc hd,u-v,.sub hu hv,by grind⟩
  | @smul v b t _ a =>
    obtain ⟨c,hc,u,hu,p⟩ := a
    exact ⟨b*c,s.mul t hc,b*u,.smul t hu,by grind⟩

theorem closed_inv (s : Base S) (nz : x≠0)
    (h : Span S (powers x n) (x^n)) (points : ∀i:Nat, Span S b (x^i)) :
    Span S b x⁻¹ := by
  induction n with
  | zero => have := exponent_pos h;omega
  | succ n ih =>
    obtain ⟨c,hc,v,hv,p⟩ := const_term s h
    rw [Semiring.pow_succ] at p
    by_cases eq : c=0
    · have t : x^n=v := by grind
      exact ih (by rw [t];exact hv)
    have k : Span S b v := by
      refine transfer hv ?_
      intro z hz
      obtain ⟨j,_,rfl⟩ := powers_in.mp hz;exact points j
    have t : x⁻¹=c⁻¹*(x^n-v) := by
      have w := Field.inv_mul_cancel eq
      have q := Field.inv_mul_cancel nz
      have a : c⁻¹*(x^n-v)*x=1 := by grind
      grind
    rw [t];exact .smul (s.inv hc eq) (.sub (points n) k)

theorem field_span (s : Base S) (h : Span S (powers x n) (x^n)) :
    Base (Span S (powers x n)) := by
  have one : Span S (powers x n) 1 := .use (powers_in.mpr ⟨0,exponent_pos h,
    by rw [Semiring.pow_zero]⟩)
  refine ⟨.zero,one,fun t u=>.sub t u,fun t u=>closed_prod h t u,?_⟩
  intro y hy nz
  have d (i : Nat) : Span S (powers x n) (y^i) := by
    induction i with
    | zero => rw [Semiring.pow_zero];exact one
    | succ i ih => rw [Semiring.pow_succ];exact closed_prod h ih hy
  obtain ⟨m,hm⟩ := dependence s _ d
  exact closed_inv s nz hm d

theorem Dep.single (s : Base S) (h : Dep S x) : FiniteOver S (Gen S [x]) := by
  obtain ⟨n,d⟩ := h
  have fs := field_span s d
  have sub : Below S (Span S (powers x n)) := by
    intro u a
    simpa only [Semiring.mul_one] using Span.smul a fs.one
  refine ⟨powers x n, Gen.into fs sub ?_⟩
  intro u hu
  rw [List.mem_singleton.mp hu]
  simpa only [Semiring.one_mul] using pow_closed d fs.one


theorem FiniteOver.thin (h : FiniteOver S T) (sub : Below U T) : FiniteOver S U := by
  obtain ⟨l,a⟩ := h
  exact ⟨l,fun _ hx=>a (sub hx)⟩

theorem FiniteOver.self (S : K→Prop) : FiniteOver S S :=
  ⟨[1],fun x h=>by simpa only [Semiring.mul_one] using
    (Span.smul h (Span.use (by simp : (1:K)∈[1])))⟩

theorem Dep.lift (a : Dep S x) (h : Below S T) : Dep T x := by
  obtain ⟨n,d⟩ := a
  exact ⟨n,h.jump d⟩

theorem finite_gen (s : Base S) (w : ∀x∈l, Dep S x) : FiniteOver S (Gen S l) := by
  induction l with
  | nil => exact (FiniteOver.self S).thin (Gen.into s (fun _ h=>h) (by simp))
  | cons x l ih =>
    have b := Gen.base S l
    have h := ih (fun y hy=>w _ (List.mem_cons_of_mem _ hy))
    have j := (w x (by simp)).lift (Gen.sub S l)
    have r := h.trans b (j.single b)
    refine r.thin (Gen.into (Gen.base _ _) (fun _ v=>Gen.sub _ _ (Gen.sub _ _ v)) ?_)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · exact Gen.has _ (by simp)
    · exact Gen.sub _ _ (Gen.has _ h')

end
end Aperture101.Drift
