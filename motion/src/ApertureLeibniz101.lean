import ApertureCloud101
/- Derivations on a predicate subfield and truncated differential polynomials. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

def Unramified (K : Type) [Field K] := ∀n:Nat,0<n→(n:K)≠0

theorem Unramified.cloud (c:Unramified K) (A:Ultra) : Unramified (Cloud A K) :=
  fun n h=> (diff_iff A (fun _=>(n:K)) (fun _=>0)).mpr (A.all (fun _=>c n h))

structure Diff (S:K→Prop) where
  fn : K→K
  val : ∀{x}, S x → S (fn x)
  sub : ∀{x y}, S x → S y → fn (x-y)=fn x-fn y
  mul : ∀{x y}, S x → S y → fn (x*y)=fn x*y+x*fn y

variable {D:Diff S}

def idle (s:Base S) : Diff S where
  fn _ := 0
  val _:=s.zero
  sub _ _:=by grind
  mul _ _:=by grind

theorem Diff.zero (D:Diff S) (s:Base S) : D.fn 0=0 := by
  have a:=D.sub s.zero s.zero
  grind

theorem Diff.one (D:Diff S) (s:Base S) : D.fn 1=0 := by
  have a:=D.mul s.one s.one
  grind

theorem Diff.add (D:Diff S) (s:Base S) (a:S x) (b:S y) :
    D.fn (x+y)=D.fn x+D.fn y := by
  rw [show x+y=x-(0-y) by grind,D.sub a (s.sub s.zero b),D.sub s.zero b,D.zero s]
  grind

def prime (x:K) : Nat → K
  | 0=>0
  | n+1=>prime x n*x+x^n

theorem prime_succ (x:K) (n:Nat) : prime x (n+1)=((n+1:Nat):K)*x^n := by
  induction n with
  | zero=>simp only [prime,Semiring.pow_zero,Semiring.natCast_succ,Semiring.natCast_zero];grind
  | succ n ih=>
    rw [prime,ih,Semiring.natCast_succ,Semiring.pow_succ]
    grind

theorem Diff.pow (D:Diff S) (s:Base S) (a:S x) (n:Nat) :
    D.fn (x^n)=prime x n*D.fn x := by
  induction n with
  | zero=>rw [prime,Semiring.pow_zero,D.one s];grind
  | succ n ih=>rw [Semiring.pow_succ,D.mul (power_in s a n) a,ih,prime];grind

/-- Powers with one variable and its formal speed w. -/
inductive TracePoly (D:Diff S) (x w:K) (n:Nat) : K→K→Prop
  | zero : TracePoly D x w n 0 0
  | unit (j:Nat) : j<n → TracePoly D x w n (x^j) (prime x j*w)
  | sub {u v a b:K} : TracePoly D x w n u v → TracePoly D x w n a b →
      TracePoly D x w n (u-a) (v-b)
  | scale {u v c:K} : S c → TracePoly D x w n u v →
      TracePoly D x w n (c*u) (D.fn c*u+c*v)

namespace TracePoly

theorem value (h:TracePoly D x w n y z) : Span S (powers x n) y := by
  induction h with
  | zero=>exact .zero
  | unit j t=>exact .use (powers_in.mpr ⟨j,t,rfl⟩)
  | sub _ _ p q=>exact .sub p q
  | scale h _ p=>exact .smul h p

theorem extend (h:TracePoly D x w n y z) (t:n≤m) : TracePoly D x w m y z := by
  induction h with
  | zero=>exact .zero
  | unit j l=>exact .unit j (by omega)
  | sub _ _ p q=>exact .sub p q
  | scale h _ p=>exact .scale h p

theorem plus (l:TracePoly D x w n y z) (r:TracePoly D x w n u v) :
    TracePoly D x w n (y+u) (z+v) := by
  rw [show y+u=y-(0-u) by grind,show z+v=z-(0-v) by grind]
  exact .sub l (.sub .zero r)

theorem coeff (a:S y) (n:0<k) : TracePoly D x w k y (D.fn y) := by
  simpa only [prime,Semiring.pow_zero,Semiring.mul_one,Semiring.zero_mul,Semiring.mul_zero,
    Semiring.add_zero] using scale a (unit (D:=D) (x:=x) (w:=w) 0 n)

theorem split (s:Base S) (h:TracePoly D x w (n+1) y z) :
    ∃c,S c ∧ TracePoly D x w n (y-c*x^n) (z-(D.fn c*x^n+c*(prime x n*w))) := by
  induction h with
  | zero=>exact ⟨0,s.zero,by rw [D.zero s,show 0-0*x^n=0 by grind,show 0-(0*x^n+0*(prime x n*w))=0 by grind];exact .zero⟩
  | unit j t=>
    by_cases e:j=n
    · subst j
      refine ⟨1,s.one,?_⟩
      rw [D.one s,show x^n-1*x^n=0 by grind,
        show prime x n*w-(0*x^n+1*(prime x n*w))=0 by grind]
      exact .zero
    refine ⟨0,s.zero,?_⟩
    rw [D.zero s,show x^j-0*x^n=x^j by grind,
      show prime x j*w-(0*x^n+0*(prime x n*w))=prime x j*w by grind]
    exact .unit j (by omega)
  | @sub a b i j _ _ l r=>
    obtain ⟨p,sp,l⟩:=l
    obtain ⟨q,sq,r⟩:=r
    refine ⟨p-q,s.sub sp sq,?_⟩
    rw [D.sub sp sq]
    rw [show a-i-(p-q)*x^n=(a-p*x^n)-(i-q*x^n) by grind,
      show b-j-((D.fn p-D.fn q)*x^n+(p-q)*(prime x n*w))=
        (b-(D.fn p*x^n+p*(prime x n*w)))-(j-(D.fn q*x^n+q*(prime x n*w))) by grind]
    exact .sub l r
  | @scale a b i si _ l=>
    obtain ⟨p,sp,l⟩:=l
    refine ⟨i*p,s.mul si sp,?_⟩
    rw [D.mul si sp]
    rw [show i*a-i*p*x^n=i*(a-p*x^n) by grind,
      show D.fn i*a+i*b-((D.fn i*p+i*D.fn p)*x^n+i*p*(prime x n*w))=
        D.fn i*(a-p*x^n)+i*(b-(D.fn p*x^n+p*(prime x n*w))) by grind]
    exact .scale si l

end TracePoly

def Minimal (S:K→Prop) (x:K) (n:Nat) := ∀k<n,¬Span S (powers x k) (x^k)

theorem TracePoly.unique0 (s:Base S) (m:Minimal S x n)
    (p:TracePoly D x w n y z) (h:y=0) : z=0 := by
  induction n generalizing y z with
  | zero=>
    clear h
    induction p with
    | zero=>rfl
    | unit _ lt=>omega
    | sub _ _ i j=>grind
    | scale c h ih=>have:=span_empty h.value;grind
  | succ n ih=>
    subst y
    obtain ⟨c,u,q⟩:=p.split s
    by_cases e:c=0
    · subst c
      rw [D.zero s,show z-(0*x^n+0*(prime x n*w))=z by grind] at q
      exact ih (fun k h=>m k (by omega)) q (by grind)
    have a:=Span.smul (s.inv u e) (Span.sub .zero q.value)
    rw [show c⁻¹*(0-(0-c*x^n))=x^n by grind] at a
    exact (m n (by omega) a).elim

end
end Aperture101.Motion
