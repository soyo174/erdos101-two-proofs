import ApertureAtlas101
/- No polynomial or basis machinery: a single-column exchange in a finite span. -/
namespace Aperture101.Drift
open Lean.Grind Classical Trace
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {x y z u v a c : K} {b l r p q : List K}
  {S T U W : K→Prop} {d k m n : Nat}


def Below (S T : K→Prop) := ∀ ⦃x⦄, S x → T x

theorem Below.jump (h : Below S T) (a : Span S l x) : Span T l x := by
  induction a with
  | zero => exact .zero
  | use e => exact .use e
  | sub _ _ v w => exact .sub v w
  | smul e _ v => exact .smul (h e) v

theorem transfer (a : Span S l x) (h : ∀ y∈l, Span S b y) : Span S b x := by
  induction a with
  | zero => exact .zero
  | use e => exact h _ e
  | sub _ _ v w => exact .sub v w
  | smul e _ v => exact .smul e v

theorem isolate (s : Base S) (a : Span S (x::l) y) :
    ∃c, S c ∧ Span S l (y-c*x) := by
  induction a with
  | zero => exact ⟨0,s.zero,by rw [Semiring.zero_mul];exact .sub .zero .zero⟩
  | @use y e =>
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨1,s.one,by rw [show y-1*y=0 by grind];exact .zero⟩
    · exact ⟨0,s.zero,by rw [Semiring.zero_mul];exact .sub (.use e) .zero⟩
  | @sub a b _ _ h i =>
    obtain ⟨c,hc,u⟩ := h
    obtain ⟨d,hd,v⟩ := i
    exact ⟨c-d,s.sub hc hd,by rw [show a-b-(c-d)*x=(a-c*x)-(b-d*x) by grind];exact .sub u v⟩
  | @smul a b hb _ i =>
    obtain ⟨c,hc,u⟩ := i
    exact ⟨b*c,s.mul hb hc,by rw [show b*a-b*c*x=b*(a-c*x) by grind];exact .smul hb u⟩

theorem pivot (s : Base S) (h : Span S (x::l) y) (out : ¬Span S l y) :
    Span S (y::l) x := by
  obtain ⟨c,hc,u⟩ := isolate s h
  have nz : c≠0 := by
    intro zero
    rw [zero,show y-0*x=y by grind] at u
    exact out u
  have g : Span S (y::l) (c*x) := by
    rw [show c*x=y-(y-c*x) by grind]
    exact .sub (.use (by simp)) (u.extend (List.subset_cons_of_subset _ (List.Subset.refl _)))
  have f := Span.smul (s.inv hc nz) g
  rwa [←Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul] at f

theorem exchange (s : Base S) (h : Span S (b++l) y) (out : ¬Span S l y) :
    ∃r:List K,r.length+1=b.length ∧ ∀x∈b++l, Span S (r++(y::l)) x := by
  induction b with
  | nil => exact (out (by simpa using h)).elim
  | cons x b ih =>
    rw [List.cons_append] at h
    by_cases next : Span S (b++l) y
    · obtain ⟨r,e,all⟩ := ih next
      refine ⟨x::r,by rw [List.length_cons,List.length_cons];omega,?_⟩
      intro v hv
      rw [List.cons_append] at hv ⊢
      rcases List.mem_cons.mp hv with rfl|a
      · exact .use (by simp)
      · exact (all _ a).extend (List.subset_cons_of_subset _ (List.Subset.refl _))
    refine ⟨b,rfl,?_⟩
    intro v hv
    rw [List.cons_append] at hv
    have sub : y::(b++l)⊆b++(y::l) := by
      intro a ha
      simp only [List.mem_append,List.mem_cons] at ha ⊢
      grind
    rcases List.mem_cons.mp hv with rfl|a
    · exact (pivot s h next).extend sub
    · exact .use (sub (List.mem_cons_of_mem _ a))


def powers (x : K) : Nat→List K
| 0 => []
| n+1 => x^n :: powers x n

def Dep (S : K→Prop) (x : K) := ∃n:Nat, Span S (powers x n) (x^n)

def FiniteOver (S T : K→Prop) := ∃b:List K,∀ ⦃x⦄, T x → Span S b x

theorem dependence (s : Base S) (b : List K) (h : ∀n:Nat,Span S b (x^n)) :
    Dep S x := by
  apply Classical.byContradiction
  intro failure
  have run (n : Nat) : ∃r:List K,r.length+n=b.length ∧
      ∀m:Nat,Span S (r++powers x n) (x^m) := by
    induction n with
    | zero => exact ⟨b,by simp,by simpa [powers] using h⟩
    | succ n ih =>
      obtain ⟨q,e,g⟩ := ih
      obtain ⟨r,f,j⟩ := exchange s (g n) (fun a=>failure ⟨n,a⟩)
      exact ⟨r,by omega,fun m=>transfer (g m) j⟩
  obtain ⟨_,lim,_⟩ := run (b.length+1)
  omega

theorem power_in (s : Base S) (a : S x) (k : Nat) : S (x^k) := by
  induction k with
  | zero => rw [Semiring.pow_zero];exact s.one
  | succ k ih => rw [Semiring.pow_succ];exact s.mul ih a

theorem FiniteOver.dep (h : FiniteOver S T) (s : Base S) (t : Base T) (v : T x) :
    Dep S x := by
  obtain ⟨b,w⟩ := h
  exact dependence s b (fun m=>w (power_in t v m))


theorem FiniteOver.trans (left : FiniteOver S T) (middle : Base T)
    (right : FiniteOver T U) : FiniteOver S U := by
  obtain ⟨b,bh⟩ := left
  obtain ⟨l,lh⟩ := right
  refine ⟨times b l,?_⟩
  intro x hx
  suffices claim : ∀x,Span T l x → ∀c,T c → Span S (times b l) (c*x) by
    simpa only [Semiring.one_mul] using claim x (lh hx) 1 middle.one
  intro z hz
  induction hz with
  | zero => intro c _;rw [Semiring.mul_zero];exact .zero
  | use a => intro c hc;exact (bh hc).prod (.use a)
  | @sub v w _ _ i j =>
    intro c hc
    rw [show c*(v-w)=c*v-c*w by grind];exact .sub (i c hc) (j c hc)
  | smul h _ j =>
    intro c hc
    rw [←Semiring.mul_assoc]
    exact j _ (middle.mul hc h)

theorem FiniteOver.lift (h : FiniteOver S U) (up : Below S T) : FiniteOver T U := by
  obtain ⟨b,w⟩ := h
  exact ⟨b,fun _ a=>up.jump (w a)⟩

end
end Aperture101.Drift
