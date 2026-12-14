import ApertureDetach101
/- Any algebraic plane-curve point appearing on a nonpermanent line is algebraic over the two line coordinates. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}

variable {T:K→Prop} {f g h:K→K} {u v:K}

theorem Defined.thread (proof:Defined S P) (b:Base T) (s:Below S T)
    (a:Unary T f) (w:Unary T g) (r:Unary T h) :
    Unary T (fun t=>P.at3 (f t) (g t) (h t)) := by
  induction P with
  | lit x=>exact .const (s proof)
  | var i=>cases i;exact a;exact w;exact r
  | sub p q ih jh=>
    have m:Defined S p ∧ Defined S q:=proof
    exact (unary b).sub (ih m.1) (jh m.2)
  | mul p q ih jh=>
    have m:Defined S p ∧ Defined S q:=proof
    exact (unary b).mul (ih m.1) (jh m.2)

theorem free_line (p:Defined S P) (e:P.at3 x x (u*x+v)=0)
    (d:¬Dep (Gen S [u,v]) x) :
    ∀t,P.at3 t t (u*t+v)=0 := by
  have a:=Gen.base S [u,v]
  have k:=Unary.variableZ a
  have m:=unary a
  have r:Unary (Gen S [u,v]) (fun t=>u*t+v):=by
    rw [show (fun t=>u*t+v)=(fun t=>u*t-(0-v)) by funext;grind]
    exact m.sub (m.mul (.const (Gen.has _ (by simp))) k)
      (.const (a.sub a.zero (Gen.has _ (by simp))))
  exact (p.thread a (Gen.sub _ _) k k r).rigid a d e

theorem on_curve (p:Defined S P) (b:Base S) (m:S x) (e:P.at3 x x y=0)
    (n:P.at3 x x z≠0) : Dep S y := by
  apply Classical.byContradiction
  intro no
  exact n ((p.thread b (Below.self _) (.const m) (.const m) (.variableZ b)).rigid b no e z)

theorem two_heights (b:Base S) (a:S x) (d:S y) (n:x≠y) (f:S (u*x+v)) (g:S (u*y+v)) :
    S u ∧ S v := by
  have r:x-y≠0:=by grind
  have k:=b.mul (b.inv (b.sub a d) r) (b.sub f g)
  rw [show u*x+v-(u*y+v)=(x-y)*u by grind,←Semiring.mul_assoc,Field.inv_mul_cancel r,
    Semiring.one_mul] at k
  exact ⟨k,by simpa only [show u*x+v-u*x=v by grind] using b.sub f (b.mul k a)⟩

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem one_relation (cp:Supremum K) (b:Base S) (d:Dep (Gen S [x]) y) :
    ∃P:Form K,Defined S P ∧ P.at3 x x y=0 ∧ ∃z,P.at3 x x z≠0 := by
  have h:=d.lift (Gen.down (Below.self _) (show [x]⊆[x,x] by simp))
  obtain ⟨l,u,v,p,_,_,g,e,a,r⟩:=isolated cp (Gen.base _ _) h
  obtain ⟨s,w,i,f,⟨P,p,rfl⟩,t⟩:=clear_coefficients b l p
  have k:monic l u≠0:=fun m=>by have:=r u (Std.le_refl _) (by grind) m;grind
  refine ⟨P,p,?_,u,?_⟩
  · change row P (x,x) y=0;rw [t,a];grind
  · change row P (x,x) u≠0;rw [t];grind

theorem specialize_twice (cp:Supremum K) (b:Base S) (n:P.at3 x x z≠0) (d:¬S x) :
    ∃a b:K,S a ∧ S b ∧ a≠b ∧ P.at3 a a z≠0 ∧ P.at3 b b z≠0 := by
  have q (i:Nat) : ∃t,S t ∧ Box (tiny K i) (t-x) := by
    obtain ⟨a,k,s⟩:=covers cp b (tiny_pos K i) x
    exact ⟨a,k,by unfold Box at *;grind⟩
  let Y:=fun i=>choose (q i)
  have h:Follows free Y x:=convergent (tiny_close free cp (fun i=>(choose_spec (q i)).2))
  have j:∃t,S t ∧ P.at3 t t z≠0:=by
    apply Classical.byContradiction
    intro no
    exact n (form_limit h h (Follows.fixed free z) (fun i=>Classical.byContradiction
      (fun e=>no ⟨_,(choose_spec (q i)).1,e⟩)))
  obtain ⟨a,s,m⟩:=j
  apply Classical.byContradiction
  intro no
  let Q:=P.mul (.sub (.var .x) (.lit a))
  have w:Q.at3 x x z=0:=by
    apply form_limit h h (Follows.fixed free z)
    intro i
    change P.at3 (Y i) (Y i) z*(Y i-a)=0
    by_cases eq:a=Y i
    · grind
    have l:P.at3 (Y i) (Y i) z=0:=Classical.byContradiction
      (fun e=>no ⟨_,_,s,(choose_spec (q i)).1,eq,m,e⟩)
    grind
  change P.at3 x x z*(x-a)=0 at w
  grind

theorem meets_curve (cp:Supremum K) (b:Base S) (closed:∀a,Dep S a→ S a)
    (nonfixed:¬(S u ∧ S v)) (thin:¬Free S [x,u*x+v]) :
    Dep (Gen S [u,v]) x := by
  apply Classical.byContradiction
  intro no
  have d:¬Dep S x:=fun h=>no (h.lift (Gen.sub _ _))
  have z:¬S x:=fun h=>d ((FiniteOver.self S).dep b b h)
  have g:Dep (Gen S [x]) (u*x+v):=Classical.byContradiction fun n=>thin (.cons d (.cons n .nil))
  obtain ⟨P,p,w,k,e⟩:=one_relation cp b g
  obtain ⟨r,t,m,n,i,j,l⟩:=specialize_twice cp b e z
  have h:=free_line p w no
  exact nonfixed (two_heights b m n i (closed _ (on_curve p b m (h r) j))
    (closed _ (on_curve p b n (h t) l)))
end
end Aperture101.Sundial
