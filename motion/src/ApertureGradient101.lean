import ApertureMinima101
/- Elementary calculus via a single ultrafilter; the secant at a coincident argument may be assigned its limiting value. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {A:Ultra}
    {x y z l r t a b c d e s w p q ε δ:K}
    {u v:Nat→K} {f g:K→K}

def Grad (A:Ultra) (f:K→K) (x y:K) :=
  ∀u:Nat→K,Follows A u x→∃v:Nat→K,Follows A v y ∧ A.p (fun n=>f (u n)-f x=(u n-x)*v n)

def Regular (A:Ultra) (f:K→K) (x:K) :=
  ∀u:Nat→K,Follows A u x→Follows A (fun n=>f (u n)) (f x)

def Interval (a b x:K) := a≤x ∧ x≤b
def Interior (a b x:K) := a<x ∧ x<b

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Grad.of_cloud
    (m:∀u:Nat→K,Follows A u x→∃v:Cloud A K,Shadow A v y ∧
      mk A (fun n=>f (u n)) - mk A (fun _=>f x) = (mk A u - mk A (fun _=>x))*v) :
    Grad A f x y := by
  intro u c
  obtain ⟨_,⟨v,rfl,h⟩,s⟩:=m u c
  exact ⟨_,h,(agree_iff A _ _).mp s⟩

theorem approaching (p:Follows A u x) (q:Follows A v y) :
    Follows A (fun n=>u n+v n) (x+y) := by
  have f:=p.sub ((Follows.fixed A 0).sub q)
  rw [show (fun n=>u n-(0-v n))=(fun n=>u n+v n) by funext n;grind,
      show x-(0-y)=x+y by grind] at f
  exact f

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem aligned (p:Follows A u x) (q:A.p (fun n=>u n=v n)) : Follows A v x := by
  intro d c
  exact A.more (A.both q (p _ c)) (fun _ h=>by rw [←h.1];exact h.2)

theorem stays (p:Follows A u x) (nx:x≠0) : A.p (fun n=>u n≠0) := by
  by_cases a:0<x
  · exact A.more (compare_steps (Follows.fixed A 0) p a) fun _ h=>by grind
  exact A.more (compare_steps p (Follows.fixed A 0) (by grind)) fun _ h=>by grind

theorem lives (p:Follows A u x) (h:Interior a b x) : A.p (fun n=>Interior a b (u n)) :=
  A.both (compare_steps (Follows.fixed A a) p h.1) (compare_steps p (Follows.fixed A b) h.2)

theorem Grad.regular (h:Grad A f x y) : Regular A f x := by
  intro u p
  obtain ⟨v,m,e⟩:=h u p
  have t:=approaching (Follows.fixed A (f x)) ((p.sub (Follows.fixed A x)).prod m)
  rw [show f x+(x-x)*y=f x by grind] at t
  exact aligned t (A.more e fun _ b=>by grind)

theorem Grad.constants (A:Ultra) (x y:K) : Grad A (fun _=>y) x 0 :=
  fun _ _=>⟨_,Follows.fixed A 0,A.all fun _=>by grind⟩

theorem Grad.identity (A:Ultra) (x:K) : Grad A (fun z=>z) x 1 :=
  fun _ _=>⟨_,Follows.fixed A 1,A.all fun _=>by grind⟩

theorem Grad.sub (h:Grad A f x y) (k:Grad A g x z) : Grad A (fun t=>f t-g t) x (y-z) := by
  intro u p
  obtain ⟨a,m,e⟩:=h u p
  obtain ⟨b,n,w⟩:=k u p
  exact ⟨_,m.sub n,A.more (A.both e w) (fun _ j=>by grind)⟩

theorem Grad.add (h:Grad A f x y) (k:Grad A g x z) : Grad A (fun t=>f t+g t) x (y+z) := by
  intro u p
  obtain ⟨a,m,e⟩:=h u p
  obtain ⟨b,n,w⟩:=k u p
  exact ⟨_,approaching m n,A.more (A.both e w) (fun _ j=>by grind)⟩

theorem Grad.prod (h:Grad A f x y) (k:Grad A g x z) :
    Grad A (fun t=>f t*g t) x (y*g x+f x*z) := by
  intro u p
  obtain ⟨a,m,e⟩:=h u p
  obtain ⟨b,n,w⟩:=k u p
  exact ⟨_,approaching (m.prod (k.regular u p)) ((Follows.fixed A (f x)).prod n),
    A.more (A.both e w) (fun _ j=>by grind)⟩

theorem Grad.inv (h:Grad A f x y) (w:f x≠0) :
    Grad A (fun t=>(f t)⁻¹) x ((0-y)*(f x)⁻¹*(f x)⁻¹) := by
  intro u p
  obtain ⟨a,m,e⟩:=h u p
  have j:=h.regular u p
  refine ⟨_,(((Follows.fixed A 0).sub m).prod (Follows.fixed A (f x)⁻¹)).prod (j.inv w),
    A.more (A.both e (stays j w)) ?_⟩
  rintro n ⟨q,v⟩
  have a:=Field.inv_mul_cancel w
  have b:=Field.inv_mul_cancel v
  grind

theorem Grad.comp (k:Grad A g (f x) z) (h:Grad A f x y) :
    Grad A (fun t=>g (f t)) x (z*y) := by
  intro u p
  obtain ⟨a,m,e⟩:=h u p
  obtain ⟨b,n,w⟩:=k _ (h.regular u p)
  exact ⟨_,n.prod m,A.more (A.both e w) (fun _ j=>by grind)⟩

theorem Regular.prod (h:Regular A f x) (k:Regular A g x) :
    Regular A (fun t=>f t*g t) x := fun u p=>(h u p).prod (k u p)

theorem Regular.inv (h:Regular A f x) (n:f x≠0) :
    Regular A (fun t=>(f t)⁻¹) x := fun u p=>(h u p).inv n
end
end Aperture101.Sundial
