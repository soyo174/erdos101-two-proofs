import ApertureDefined101
/- Finite powers with a parameter-dependent coefficient ring. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable {B:(I→K)→Prop} {f g : I→K→K} {r s : I→K}

structure RingOf (B:(I→K)→Prop) : Prop where
  zero : B (fun _=>0)
  one : B (fun _=>1)
  sub : ∀{r s}, B r → B s → B (fun u=>r u-s u)
  mul : ∀{r s}, B r → B s → B (fun u=>r u*s u)

inductive Degree (B:(I→K)→Prop) (n:Nat) : (I→K→K)→Prop
  | zero : Degree B n (fun _ _=>0)
  | pow {r:I→K} {j:Nat} : B r → j<n → Degree B n (fun u z=>r u*z^j)
  | sub {f g:I→K→K} : Degree B n f → Degree B n g → Degree B n (fun u z=>f u z-g u z)

theorem Degree.add (h:Degree B n f) (w:Degree B n g) : Degree B n (fun u z=>f u z+g u z) := by
  rw [show (fun u z=>f u z+g u z)=(fun u z=>f u z-(0-g u z)) by funext;grind]
  exact h.sub (.sub .zero w)

theorem Degree.more (h:Degree B n f) (e:n≤m) : Degree B m f := by
  induction h with
  | zero => exact .zero
  | pow p r => exact .pow p (by omega)
  | sub _ _ u v => exact .sub u v

theorem Degree.small (h:Degree B n f) (e:n=0) : f=(fun _ _=>0) := by
  induction h with
  | zero => rfl
  | pow p r => omega
  | sub _ _ u v => rw [u,v];funext;grind

theorem Degree.const (p:B r) : Degree B 1 (fun u _=>r u) := by
  simpa only [Semiring.pow_zero,Semiring.mul_one] using
    (Degree.pow p (show 0<1 by omega))

theorem Degree.variableZ (o:RingOf B) : Degree B 2 (fun _ z=>z) := by
  simpa only [Semiring.pow_one,Semiring.one_mul] using
    (Degree.pow o.one (show 1<2 by omega))

theorem Degree.scale (h:Degree B n f) (o:RingOf B) (p:B r) :
    Degree B n (fun u z=>r u*f u z) := by
  induction h with
  | zero=>simp only [Semiring.mul_zero];exact .zero
  | pow k e=>simpa only [Semiring.mul_assoc] using Degree.pow (o.mul p k) e
  | sub _ _ a b=>
    have q:=a.sub b
    grind

theorem Degree.shift (h:Degree B n f) (j:Nat) : Degree B (n+j) (fun u z=>f u z*z^j) := by
  induction h with
  | zero=>simp only [Semiring.zero_mul];exact .zero
  | @pow r k p e=>
    simpa only [Semiring.mul_assoc,Semiring.pow_add] using
      (Degree.pow p (show k+j<n+j by omega))
  | @sub f g _ _ a b=>
    rw [show (fun u z=>(f u z-g u z)*z^j)=(fun u z=>f u z*z^j-g u z*z^j) by funext;grind]
    exact a.sub b

theorem Degree.mul (h:Degree B n f) (w:Degree B m g) (o:RingOf B) : Degree B (m+n) (fun u z=>f u z*g u z) := by
  induction h with
  | zero=>simp only [Semiring.zero_mul];exact .zero
  | @pow r k p e=>
    rw [show (fun u z=>r u*z^k*g u z)=(fun u z=>r u*g u z*z^k) by funext;grind]
    exact ((w.scale o p).shift k).more (by omega)
  | @sub f h _ _ a b=>
    rw [show (fun u z=>(f u z-h u z)*g u z)=(fun u z=>f u z*g u z-h u z*g u z) by funext;grind]
    exact a.sub b

theorem Degree.last (h:Degree B (n+1) f) (o:RingOf B) :
    ∃r:I→K,B r ∧ ∃g:I→K→K,Degree B n g ∧ ∀u z,f u z=r u*z^n+g u z := by
  induction h with
  | zero=>exact ⟨_,o.zero,_,.zero,by intros;grind⟩
  | @pow r j p e=>
    by_cases c:j=n
    · subst j;exact ⟨r,p,_,.zero,by intros;grind⟩
    exact ⟨_,o.zero,_,.pow p (show j<n by omega),by intros;grind⟩
  | sub _ _ a b=>
    obtain ⟨r,p,f,g,h⟩:=a
    obtain ⟨s,q,l,m,j⟩:=b
    exact ⟨_,o.sub p q,_,.sub g m,fun u z=>by simp only [h,j];grind⟩

theorem Degree.span {t:I} (h:Degree B n f) (c:∀r,B r→S (r t)) (x:K) :
    Span S (powers x n) (f t x) := by
  induction h with
  | zero=>exact .zero
  | pow p e=>exact .smul (c _ p) (.use (powers_in.mpr ⟨_,e,rfl⟩))
  | sub _ _ a b=>exact .sub a b

theorem Degree.rigid (h:Degree B n f) (o:RingOf B) (b:Base S) {t:I}
    (c:∀r,B r→S (r t)) (d:∀r,B r→r t=0→∀v,r v=0) (w:¬Dep S x) (z:f t x=0) :
    ∀u v,f u v=0 := by
  induction n generalizing f with
  | zero => rw [h.small rfl];intros;rfl
  | succ n ih =>
    obtain ⟨r,p,g,q,e⟩:=h.last o
    have hp : r t=0 := by
      apply Classical.byContradiction
      intro k
      have m:=q.span c x
      have l:=e t x
      have y:=Field.inv_mul_cancel k
      have v:x^n=(r t)⁻¹*(0-g t x):=by
        rw [show 0-g t x=r t*x^n by grind,←Semiring.mul_assoc,y,Semiring.one_mul]
      apply w
      exact ⟨n, by
        have T:=Span.smul (b.inv (c _ p) k) (Span.sub .zero m)
        rw [←v] at T
        exact T⟩
    have m:=d _ p hp
    rw [e,hp] at z
    have u:=ih q (by grind)
    intro i j
    rw [e,m,u]
    grind

end
end Aperture101.Sundial
