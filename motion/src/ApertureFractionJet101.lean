import ApertureSecular101
/- Differential graph on the field of rational expressions in one variable. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {D:Diff S}

def Ink (D:Diff S) (x w y z:K) := ∃n,TracePoly D x w n y z

theorem Ink.zero : Ink D x w 0 0 := ⟨0,.zero⟩

theorem Ink.one : Ink D x w 1 0 := by
  simpa only [Semiring.pow_zero,prime,Semiring.zero_mul] using
    (show Ink D x w (x^0) (prime x 0*w) from ⟨1,.unit _ (by decide)⟩)

theorem Ink.sub (h:Ink D x w y z) (t:Ink D x w u v) : Ink D x w (y-u) (z-v) := by
  obtain ⟨m,h⟩:=h
  obtain ⟨n,t⟩:=t
  exact ⟨m+n,.sub (h.extend (by omega)) (t.extend (by omega))⟩

theorem Ink.scale (h:Ink D x w y z) (c:S a) : Ink D x w (a*y) (D.fn a*y+a*z) := by
  obtain ⟨m,h⟩:=h
  exact ⟨m,.scale c h⟩

theorem Ink.next (h:Ink D x w y z) : Ink D x w (y*x) (z*x+y*w) := by
  obtain ⟨m,h⟩:=h
  exact ⟨m+1,h.next⟩

theorem Ink.mul (h:Ink D x w y z) (t:Ink D x w u v) : Ink D x w (y*u) (z*u+y*v) := by
  obtain ⟨m,t⟩:=t
  induction t with
  | zero=>rw [show y*0=0 by grind,show z*0+0=0 by grind];exact .zero
  | unit j lt=>
    clear lt
    induction j with
    | zero=>rw [Semiring.pow_zero,prime,show y*1=y by grind,show z*1+y*(0*w)=z by grind];exact h
    | succ j ih=>
      rw [Semiring.pow_succ,←Semiring.mul_assoc,
          show z*(x^j*x)+y*(prime x (j+1)*w)=(z*x^j+y*(prime x j*w))*x+y*x^j*w by rw [prime];grind]
      exact ih.next
  | @sub a b i j _ _ l r=>
    rw [show y*(a-i)=y*a-y*i by grind,show z*(a-i)+y*(b-j)=z*a+y*b-(z*i+y*j) by grind]
    exact .sub l r
  | @scale a b c sc _ l=>
    rw [show y*(c*a)=c*(y*a) by grind,
      show z*(c*a)+y*(D.fn c*a+c*b)=D.fn c*(y*a)+c*(z*a+y*b) by grind]
    exact .scale l sc

theorem Ink.inside (h:Ink D x w y z) (p:Gen S [x] w) :
    Gen S [x] y ∧ Gen S [x] z := by
  have a:=Gen.base S [x]
  have b:=Gen.sub S [x]
  have i:Gen S [x] x:=Gen.has _ (by simp)
  obtain ⟨_,h⟩:=h
  induction h with
  | zero=>exact ⟨a.zero,a.zero⟩
  | unit j _=>
    refine ⟨power_in a i j,a.mul ?_ p⟩
    cases j with
    | zero=>exact a.zero
    | succ j=>rw [prime_succ];exact a.mul (natural a _) (power_in a i j)
  | sub _ _ l r=>exact ⟨a.sub l.1 r.1,a.sub l.2 r.2⟩
  | scale sc _ l=>exact ⟨a.mul (b sc) l.1,a.add (a.mul (b (D.val sc)) l.1) (a.mul (b sc) l.2)⟩

def Fraction (D:Diff S) (x w y z:K) := ∃a b, Ink D x w a b ∧ a≠0 ∧ Ink D x w (a*y) (b*y+a*z)

theorem Ink.toFrac (h:Ink D x w y z) : Fraction D x w y z := by
  exact ⟨1,0,.one,by grind,by rw [show 1*y=y by grind,show 0*y+1*z=z by grind];exact h⟩

theorem Fraction.sub (h:Fraction D x w y z) (t:Fraction D x w u v) :
    Fraction D x w (y-u) (z-v) := by
  obtain ⟨a,b,p,e,f⟩:=h
  obtain ⟨c,d,q,i,j⟩:=t
  refine ⟨_,_,p.mul q,by grind,?_⟩
  rw [show a*c*(y-u)=a*y*c-a*(c*u) by grind,
      show (b*c+a*d)*(y-u)+a*c*(z-v)=(b*y+a*z)*c+a*y*d-(b*(c*u)+a*(d*u+c*v)) by grind]
  exact (f.mul q).sub (p.mul j)

theorem Fraction.mul (h:Fraction D x w y z) (t:Fraction D x w u v) :
    Fraction D x w (y*u) (z*u+y*v) := by
  obtain ⟨a,b,p,e,f⟩:=h
  obtain ⟨c,d,q,i,j⟩:=t
  refine ⟨_,_,p.mul q,by grind,?_⟩
  rw [show a*c*(y*u)=a*y*(c*u) by grind,
      show (b*c+a*d)*(y*u)+a*c*(z*u+y*v)=(b*y+a*z)*(c*u)+a*y*(d*u+c*v) by grind]
  exact f.mul j

theorem Fraction.inv (h:Fraction D x w y z) (n:y≠0) :
    Fraction D x w y⁻¹ (0-z*y⁻¹*y⁻¹) := by
  obtain ⟨a,b,p,e,f⟩:=h
  refine ⟨_,_,f,by grind,?_⟩
  rw [show a*y*y⁻¹=a by grind,
      show (b*y+a*z)*y⁻¹+a*y*(0-z*y⁻¹*y⁻¹)=b by grind]
  exact p

theorem Fraction.unique (s:Sound D x w) (h:Fraction D x w y z) (t:Fraction D x w y u) : z=u := by
  obtain ⟨a,b,_,n,_,p⟩:=h.sub t
  have:=s p (by grind)
  grind

theorem Fraction.inside (h:Fraction D x w y z) (p:Gen S [x] w) : Gen S [x] z := by
  obtain ⟨a,b,d,n,f⟩:=h
  have k:=Gen.base S [x]
  have r:=d.inside p
  have j:=f.inside p
  have yy:=k.mul (k.inv r.1 n) j.1
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel n,Semiring.one_mul] at yy
  have zz:=k.mul (k.inv r.1 n) (k.sub j.2 (k.mul r.2 yy))
  rwa [show a⁻¹*(b*y+a*z-b*y)=z by grind] at zz

theorem Fraction.base (h:S y) : Fraction D x w y (D.fn y) :=
  (Ink.toFrac (show Ink D x w y (D.fn y) from ⟨1,.coeff h (by decide)⟩))

theorem Fraction.generator (D:Diff S) (x w:K) : Fraction D x w x w := by
  have g:Ink D x w (x^1) (prime x 1*w):=⟨2,.unit 1 (by decide)⟩
  rw [prime,prime,Semiring.pow_zero,Semiring.pow_succ,Semiring.pow_zero,
    show (1:K)*x=x by grind,show (0*x+1)*w=w by grind] at g
  exact g.toFrac

theorem Fraction.domain (D:Diff S) (w:K) (s:Base S) (h:Gen S [x] y) :
    ∃z,Fraction D x w y z := by
  let R:=fun y=>∃z,Fraction D x w y z
  have f:Below S R:=fun _ a=>⟨_,.base a⟩
  have b:Base R:=by
    refine ⟨f s.zero,f s.one,?_,?_,?_⟩
    · rintro _ _ ⟨_,a⟩ ⟨_,b⟩;exact ⟨_,a.sub b⟩
    · rintro _ _ ⟨_,a⟩ ⟨_,b⟩;exact ⟨_,a.mul b⟩
    · rintro _ ⟨_,a⟩ e;exact ⟨_,a.inv e⟩
  exact h _ b f (fun i hi=>by rw [List.mem_singleton.mp hi]; exact ⟨_,generator D x w⟩)

def Keeps (D:Diff S) (E:Diff T) := ∀⦃y⦄,S y→E.fn y=D.fn y

theorem extend_one (s:Base S) (p:Gen S [x] w) (h:Sound D x w) :
    ∃E:Diff (Gen S [x]),Keeps D E ∧ E.fn x=w := by
  let f:=fun y => if hy:Gen S [x] y then choose (Fraction.domain D w s hy) else 0
  have ok {y} (e:Gen S [x] y) : Fraction D x w y (f y) := by
    simp only [f,dif_pos e]
    exact choose_spec (Fraction.domain D w s e)
  let b:=Gen.base S [x]
  let E:Diff (Gen S [x]):=
    ⟨f,fun e=>(ok e).inside p,
      fun a c=>Fraction.unique h (ok (b.sub a c)) ((ok a).sub (ok c)),
      fun a c=>Fraction.unique h (ok (b.mul a c)) ((ok a).mul (ok c))⟩
  exact ⟨E,fun _ e=>Fraction.unique h (ok (Gen.sub _ _ e)) (.base e),
    Fraction.unique h (ok (Gen.has _ (by simp))) (.generator D x w)⟩

end
end Aperture101.Motion
