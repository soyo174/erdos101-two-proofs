import ApertureSteps101
/- A residue map may be undefined on unbounded values.  No standard part
   of auxiliary denominators or pins will be required. -/
namespace Aperture101.Drift
open Lean.Grind Classical Trace
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E : Type} [Field K] [Field E] {x y z u v : K} {a b c : E}
  {S U : K→Prop} {T V : E→Prop} {d k m n : Nat}


structure Residue (K E : Type) [Field K] [Field E] where
  good : K→E→Prop
  zero : good 0 0
  one : good 1 1
  uni : ∀ {x a b},good x a→good x b→a=b
  sub : ∀ {x y a b}, good x a → good y b → good (x-y) (a-b)
  mul : ∀ {x y a b}, good x a → good y b → good (x*y) (a*b)
  inv : ∀ {x a}, good x a → a≠0 → good x⁻¹ a⁻¹

namespace Residue
variable {R : Residue K E}

def Clean (R : Residue K E) (S : K→Prop) (T : E→Prop) :=
  ∀ ⦃x⦄, S x → ∃a, T a ∧ R.good x a ∧ (a=0→x=0)

theorem add (h : R.good x a) (g : R.good y b) : R.good (x+y) (a+b) := by
  rw [show x+y=x-(0-y) by grind,show a+b=a-(0-b) by grind]
  exact R.sub h (R.sub R.zero g)

theorem pow (h : R.good x a) (n : Nat) : R.good (x^n) (a^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero];exact R.one
  | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ];exact R.mul ih h

theorem clean_powers (s : Base S) (t : Base T) (h : Clean R S T)
    (x1 : R.good x a) (ind : ¬Dep T a)
    (v : Span S (powers x n) y) :
    ∃b, Span T (powers a n) b ∧ R.good y b ∧ (b=0→y=0) := by
  induction n generalizing y with
  | zero =>
    rw [span_empty v]
    exact ⟨0,.zero,R.zero,fun _=>rfl⟩
  | succ n ih =>
    rw [powers] at v ⊢
    obtain ⟨w,q,f⟩ := isolate s v
    obtain ⟨c,g,j,r⟩ := h q
    obtain ⟨b,i,p,z⟩ := ih f
    refine ⟨b+c*a^n,(i.extend (List.subset_cons_of_subset _ (List.Subset.refl _))).add
      (.smul g (.use (by simp))),?_,?_⟩
    · have eq := add p (R.mul j (pow x1 n))
      rwa [show y-w*x^n+w*x^n=y by grind] at eq
    intro hv
    have ct : c=0 := by
      apply no_multiple t ind n g
      rw [show c*a^n=0-b by grind];exact .sub .zero i
    have := r ct
    have := z (by grind)
    grind

theorem Clean.reflect (s : Base S) (t : Base T) (h : Clean R S T)
    (x1 : R.good x a) (ind : ¬Dep T a) : ¬Dep S x := by
  rintro ⟨n,g⟩
  obtain ⟨b,v,w,_⟩ := clean_powers s t h x1 ind g
  rw [R.uni w (pow x1 n)] at v
  exact ind ⟨n,v⟩

theorem Clean.step (s : Base S) (t : Base T) (h : Clean R S T)
    (x1 : R.good x a) (ind : ¬Dep T a) :
    Clean R (Gen S [x]) (Gen T [a]) := by
  intro y hy
  obtain ⟨d,hd⟩ := denom s (r:=[y]) (b:=[x]) (fun _ e=>by
    rw [List.mem_singleton.mp e];exact hy)
  obtain ⟨u,nz,v,w⟩ := hd y (by simp)
  have sub : crate d [x] ⊆ powers x (d+1) := by
    intro z hz
    obtain ⟨j,jd,t,ht,rfl⟩ := crate_at.mp hz
    rw [show t=1 by simpa [crate] using ht,Semiring.mul_one]
    exact powers_in.mpr ⟨j,by omega,rfl⟩
  obtain ⟨b,p,f,q⟩ := clean_powers s t h x1 ind (v.extend sub)
  obtain ⟨c,l,g,i⟩ := clean_powers s t h x1 ind (w.extend sub)
  have nb : b≠0 := fun z=>nz (q z)
  have gr := Gen.base T [a]
  have power : ∀t∈powers a (d+1),Gen T [a] t := by
    intro t ht
    obtain ⟨n,_,rfl⟩ := powers_in.mp ht
    exact power_in gr (Gen.has _ (by simp)) n
  refine ⟨b⁻¹*c,gr.mul (gr.inv (flat gr power p (Gen.sub _ _)) nb)
        (flat gr power l (Gen.sub _ _)),?_,?_⟩
  · have z := R.mul (R.inv f nb) g
    rwa [←Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul] at z
  intro eq
  have := i (by grind)
  grind

end Residue

end
end Aperture101.Drift
