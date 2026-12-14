import ApertureLowest101
/- Taking a partial strictly lowers polynomial degree. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable {r s:K×K→K} {f g:K×K→K→K}

theorem Degree.slice (h:Degree (Coeff S) n f) (o:Base S) : Coeff S (fun u=>f u 0) := by
  induction h with
  | zero=>exact .lit o.zero
  | @pow r j p _=>
    have d:S (0^j):=by
      cases j with
      | zero=>rw [Semiring.pow_zero];exact o.one
      | succ j=>rw [Semiring.pow_succ,Semiring.mul_zero];exact o.zero
    exact p.mul (.lit d)
  | sub _ _ a b=>exact a.sub b

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {A:Ultra}

theorem Grad.unique {q:K→K} (h:Grad A q x y) (g:Grad A q x z) (cp:Supremum K) : y=z := by
  have u:=approaching (Follows.fixed A x) (tiny_follows cp)
  rw [Semiring.add_zero] at u
  obtain ⟨v,s,m⟩:=h _ u
  obtain ⟨w,t,r⟩:=g _ u
  apply same_limit s t
  apply (agree_iff A _ _).mpr
  apply A.more (A.both m r)
  intro n c
  have d:=tiny_pos K n
  grind

theorem grad_power (A:Ultra) (b:Base S) (n:Nat) :
    ∃c:K,S c ∧ ∀x:K,Grad A (fun t=>t^(n+1)) x (c*x^n) := by
  induction n with
  | zero=>
    refine ⟨_,b.one,fun x=>?_⟩
    simp only [Nat.zero_add,Semiring.pow_zero,Semiring.pow_one,Semiring.one_mul]
    exact Grad.identity A x
  | succ n ih=>
    obtain ⟨c,w,k⟩:=ih
    refine ⟨_,b.add w b.one,fun x=>?_⟩
    have v:=(k x).prod (Grad.identity A x)
    change Grad A (fun t=>t^(n+1)*t) x (c*x^n*x+x^(n+1)*1) at v
    rw [show (fun t:K=>t^(n+1+1))=(fun t:K=>t^(n+1)*t) by funext;rw [Semiring.pow_succ],
      show (c+1)*x^(n+1)=c*x^n*x+x^(n+1)*1 by rw [Semiring.pow_succ];grind]
    exact v

theorem Degree.lower (A:Ultra) (h:Degree (Coeff S) (n+1) f) (o:Base S) :
    ∃g:K×K→K→K,Degree (Coeff S) n g ∧ ∀u v,Grad A (f u) v (g u v) := by
  induction h with
  | zero=>exact ⟨_,.zero,fun _ _=>Grad.constants _ _ _⟩
  | @pow r j p e=>
    cases j with
    | zero=>
      refine ⟨_,.zero,fun _ _=>?_⟩
      simp only [Semiring.pow_zero,Semiring.mul_one]
      exact Grad.constants _ _ _
    | succ j=>
      obtain ⟨c,d,w⟩:=grad_power A o j
      refine ⟨_,.pow (p.mul (.lit d)) (show j<n by omega),fun u v=>?_⟩
      have k:=(Grad.constants A v (r u)).prod (w v)
      change Grad A _ _ (r u*c*v^j)
      rw [show r u*c*v^j=0*v^(j+1)+r u*(c*v^j) by grind]
      exact k
  | sub _ _ a b=>
    obtain ⟨g,q,p⟩:=a
    obtain ⟨l,r,d⟩:=b
    exact ⟨_,q.sub r,fun u v=>(p u v).sub (d u v)⟩

theorem grad_x (A:Ultra) (P:Form K) (x y z:K) :
    Grad A (fun t=>P.at3 t y z) x (P.der .x x y z) := by
  induction P with
  | lit _=>exact Grad.constants _ _ _
  | var j=>
    cases j
    · exact Grad.identity _ _
    · exact Grad.constants _ _ _
    · exact Grad.constants _ _ _
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.prod b

theorem grad_y (A:Ultra) (P:Form K) (x y z:K) :
    Grad A (fun t=>P.at3 x t z) y (P.der .y x y z) := by
  induction P with
  | lit _=>exact Grad.constants _ _ _
  | var j=>
    cases j
    · exact Grad.constants _ _ _
    · exact Grad.identity _ _
    · exact Grad.constants _ _ _
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.prod b

theorem grad_z (A:Ultra) (P:Form K) (x y z:K) :
    Grad A (fun t=>P.at3 x y t) z (P.der .z x y z) := by
  induction P with
  | lit _=>exact Grad.constants _ _ _
  | var j=>
    cases j
    · exact Grad.constants _ _ _
    · exact Grad.constants _ _ _
    · exact Grad.identity _ _
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.prod b

theorem Lowest.regular_z (h:Lowest S x y z n P) (b:Base S) (cp:Supremum K) (i:Free S [x,y]) :
    P.der .z x y z≠0 := by
  obtain ⟨g,d,r⟩:=h.bounded.lower free b
  intro no
  have m:=Grad.unique (grad_z free P x y z) (r (x,y) z) cp
  have q:=h.less g d (by rw [←m,no])
  have constant (u:K×K) (a c:K) : row P u a=row P u c := by
    have k:∀z:K,Grad free (row P u) z 0:=fun z=>by rw [← q u z];exact r u z
    by_cases t:a<c
    · exact level_segment cp t (fun z _=>k z)
    by_cases v:c<a
    · exact (level_segment cp v (fun z _=>k z)).symm
    grind
  have p:row P (x,y) 0=0:=by rw [constant _ 0 z];exact h.root
  have a:=(h.bounded.slice b).rigid b i p
  obtain ⟨u,v,w⟩:=h.nonzero
  exact w ((constant u v 0).trans (a u))
end
end Aperture101.Sundial
