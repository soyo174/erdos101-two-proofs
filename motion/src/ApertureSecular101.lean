import ApertureLeibniz101
/- Formal differentiation at a separable algebraic root. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {D:Diff S}

def Sound (D:Diff S) (x w:K) := ∀{n:Nat} {y z:K}, TracePoly D x w n y z → y=0 → z=0

theorem independent (D:Diff S) (s:Base S) (i:¬Dep S x) (w:K) : Sound D x w :=
  fun {_ _ _} h=>h.unique0 s (fun k _ v=>i ⟨k,v⟩)

theorem TracePoly.next (h:TracePoly D x w m y z) :
    TracePoly D x w (m+1) (y*x) (z*x+y*w) := by
  induction h with
  | zero=>rw [show (0:K)*x=0 by grind,show (0:K)+0*w=0 by grind];exact .zero
  | unit j l=>
    rw [←Semiring.pow_succ,show prime x j*w*x+x^j*w=prime x (j+1)*w by rw [prime];grind]
    exact .unit _ (by omega)
  | @sub a b u v _ _ l r=>
    rw [show (a-u)*x=a*x-u*x by grind,show (b-v)*x+(a-u)*w=b*x+a*w-(v*x+u*w) by grind]
    exact .sub l r
  | @scale a b c sc _ h=>
    rw [show c*a*x=c*(a*x) by grind,
      show (D.fn c*a+c*b)*x+c*a*w=D.fn c*(a*x)+c*(b*x+a*w) by grind]
    exact .scale sc h

theorem TracePoly.fold (h:TracePoly D x w n (x^n) (prime x n*w))
    (p:TracePoly D x w (n+1) y z) : TracePoly D x w n y z := by
  induction p with
  | zero=>exact .zero
  | unit j t=>
    by_cases e:j=n
    · subst j;exact h
    exact .unit _ (by omega)
  | sub _ _ l r=>exact .sub l r
  | scale c _ a=>exact .scale c a

theorem TracePoly.reduce (p:TracePoly D x w m y z)
    (h:TracePoly D x w n (x^n) (prime x n*w)) : TracePoly D x w n y z := by
  induction p with
  | zero=>exact .zero
  | unit j l=>
    clear l
    have p:=exponent_pos h.value
    induction j with
    | zero=>exact .unit _ p
    | succ j ih=>
      rw [Semiring.pow_succ,show prime x (j+1)*w=prime x j*w*x+x^j*w by rw [prime];grind]
      exact fold h ih.next
  | sub _ _ l r=>exact .sub l r
  | scale c _ a=>exact .scale c a

theorem natural (s:Base S) (m:Nat) : S (m:K) := by
  induction m with
  | zero=>rw [Semiring.natCast_zero];exact s.zero
  | succ k h=>rw [Semiring.natCast_succ];exact s.add h s.one

theorem TracePoly.build (s:Base S) (D:Diff S) (h:Span S (powers x (n+1)) y) :
    ∃a b, Span S (powers x n) a ∧ Span S (powers x (n+1)) b ∧
      ∀w, TracePoly D x w (n+1) y (a*w+b) := by
  induction h with
  | zero=>exact ⟨0,0,.zero,.zero,fun w=>by rw [show 0*w+0=0 by grind];exact .zero⟩
  | use e=>
    obtain ⟨j,hj,rfl⟩:=powers_in.mp e
    refine ⟨prime x j,0,?_,.zero,fun w=>by rw [Semiring.add_zero];exact .unit _ hj⟩
    cases j with
    | zero=>exact .zero
    | succ j=>
      rw [prime_succ]
      exact .smul (natural s _) (.use (powers_in.mpr ⟨j,by omega,rfl⟩))
  | sub _ _ l r=>
    obtain ⟨a,b,aa,bb,p⟩:=l
    obtain ⟨i,j,ii,jj,q⟩:=r
    refine ⟨a-i,b-j,.sub aa ii,.sub bb jj,fun w=>?_⟩
    rw [show (a-i)*w+(b-j)=a*w+b-(i*w+j) by grind]
    exact .sub (p _) (q _)
  | @smul y c sc h l=>
    obtain ⟨a,b,aa,bb,p⟩:=l
    refine ⟨c*a,D.fn c*y+c*b,.smul sc aa,?_,fun w=>?_⟩
    · rw [show D.fn c*y+c*b=D.fn c*y-(0-c*b) by grind]
      exact .sub (.smul (D.val sc) h) (.sub .zero (.smul sc bb))
    rw [show c*a*w+(D.fn c*y+c*b)=D.fn c*y+c*(a*w+b) by grind]
    exact .scale sc (p _)

theorem earliest (h:Dep S x) :
    ∃n,Minimal S x (n+1) ∧ Span S (powers x (n+1)) (x^(n+1)) := by
  obtain ⟨m,h⟩:=h
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases v:Minimal S x m
    · have p:=exponent_pos h
      cases m with
      | zero=>omega
      | succ n=>exact ⟨_,v,h⟩
    apply Classical.byContradiction
    exact fun q=>v (fun k lt a=>q (ih k lt a))

theorem temporal (D:Diff S) (c:Unramified K) (s:Base S) (h:Dep S x) :
    ∃w,Gen S [x] w ∧ Sound D x w := by
  obtain ⟨n,m,d⟩:=earliest h
  obtain ⟨a,b,sa,sb,f⟩:=TracePoly.build s D d
  have nz:prime x (n+1)-a≠0:=by
    intro eq
    have e:a=((n+1:Nat):K)*x^n:=by rw [prime_succ] at eq;grind
    have k:=c (n+1) (by omega)
    have t:=Span.smul (s.inv (natural s _) k) sa
    rw [e,←Semiring.mul_assoc,Field.inv_mul_cancel k,Semiring.one_mul] at t
    exact m n (by omega) t
  let w:=b*(prime x (n+1)-a)⁻¹
  refine ⟨w,?_,?_⟩
  · let S':=Gen S [x]
    have k:=Gen.base S [x]
    have t:∀j:Nat,∀y∈powers x j,S' y:=by
      intro j y hy
      obtain ⟨r,_,rfl⟩:=powers_in.mp hy
      exact power_in k (Gen.has _ (by simp)) _
    exact k.mul (flat k (t _) sb (Gen.sub _ _)) (k.inv
      (k.sub (by rw [prime_succ];exact k.mul (natural k _) (power_in k (Gen.has _ (by simp)) _))
        (flat k (t _) sa (Gen.sub _ _))) nz)
  have p:=f w
  rw [show a*w+b=prime x (n+1)*w by unfold w;grind] at p
  exact fun {_ _ _} h=> (h.reduce p).unique0 s m

end
end Aperture101.Motion
