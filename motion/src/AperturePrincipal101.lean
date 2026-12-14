import ApertureLowering101
/- The vanishing ideal is principal in a neighborhood. All three formal partials are nonzero. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian Array101.Bend Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] {S : K→Prop} {x y z t a b c d : K}
    {P Q : Form K} {m n j k : Nat}
variable {r s:K×K→K} {f g:K×K→K→K}
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {A:Ultra}

theorem Coeff.nonvanishing (h:Coeff S r) (cp:Supremum K) (nz:r (x,y)≠0) :
    ∃δ:K,0<δ ∧ ∀u v, Box δ (u-x)→Box δ (v-y)→r (u,v)≠0 := by
  apply Classical.byContradiction
  intro no
  have k (n:Nat) : ∃u:K×K,Box (tiny K n) (u.1-x) ∧ Box (tiny K n) (u.2-y) ∧ r u=0 := by
    apply Classical.byContradiction
    intro q
    exact no ⟨_,tiny_pos K n,fun u v a b w=>q ⟨(u,v),a,b,w⟩⟩
  let v:=fun n=>choose (k n)
  have a:Follows free (fun n=>(v n).1) x:=convergent (tiny_close free cp (fun n=>(choose_spec (k n)).1))
  have b:Follows free (fun n=>(v n).2) y:=convergent (tiny_close free cp (fun n=>(choose_spec (k n)).2.1))
  obtain ⟨p,_,e⟩:=h.presents
  have c:Follows free (fun n=>row p (v n) 0) (row p (x,y) 0):=by
    apply Form.cont (u:=vars x y 0) (a:=fun n=>vars (v n).1 (v n).2 0)
    intro i;cases i;exact a;exact b;exact Follows.fixed free 0
  rw [e] at c
  obtain ⟨n,w⟩:=Ultra.exists_at (stays c nz)
  exact w (choose_spec (k n)).2.2

theorem Lowest.principal (h:Lowest S x y z n P) (b:Base S) (i:Free S [x,y])
    (cp:Supremum K) : Principal S P x y z := by
  intro Q t w
  obtain ⟨r,p,a,g,_,k⟩:=h.divide_form b i t w
  obtain ⟨δ,d,s⟩:=p.nonvanishing cp a
  refine ⟨δ,d,?_⟩
  intro u v w e f _ l
  have n:=s _ _ e f
  have m:r (u,v)*Q.at3 u v w=P.at3 u v w*g (u,v) w:=k _ _
  grind

theorem transfer_derivative (cp:Supremum K)
    {p q h k:K→K} {a b c d:K}
    (g₁:Grad free p x a) (g₂:Grad free q x b)
    (g₃:Grad free h x c) (g₄:Grad free k x d)
    (p₀:p x=0) (q₀:q x=0) (hn:h x≠0) (bn:b≠0)
    (id:∀u,h u*q u=p u*k u) : a≠0 := by
  have t:=g₃.prod g₂
  have eq:(fun u=>h u*q u)=(fun u=>p u*k u):=funext id
  rw [eq] at t
  have := t.unique (g₁.prod g₄) cp
  grind

theorem Lowest.regular_x (h:Lowest S x y z n P) (b:Base S) (cp:Supremum K)
    (i:Free S [x,y]) (j:Free S [y,z]) (v:Vanishing S x y z) :
    P.der .x x y z≠0 := by
  obtain ⟨_,Q,w⟩:=minimal b v.shuffle
  have p:Presents S (fun u t=>Q.at3 u.2 t u.1):=Presents.bind w.legal .argy .argz .argx
  obtain ⟨_,l⟩:=p.poly b
  obtain ⟨r,a,n,g,⟨R,_,rfl⟩,e⟩:=h.divide b i l w.root
  obtain ⟨H,_,d⟩:=a.presents
  have c:∀t,H.at3 t y z=r (t,y):=by
    intro t;change row H (t,y) z=_
    rw [d]
  apply transfer_derivative cp (grad_x free P x y z) (grad_z free Q y z x)
    (grad_x free H x y z) (grad_x free R x y z) h.root w.root (by exact (c x).symm ▸ n)
    (w.regular_z b cp j)
  intro t
  change H.at3 t y z * _=_
  rw [c]
  exact e (t,y) z

theorem Lowest.regular_y (h:Lowest S x y z n P) (b:Base S) (cp:Supremum K)
    (i:Free S [x,y]) (j:Free S [z,x]) (v:Vanishing S x y z) :
    P.der .y x y z≠0 := by
  obtain ⟨_,Q,w⟩:=minimal b v.shuffle.shuffle
  have p:Presents S (fun u t=>Q.at3 t u.1 u.2):=Presents.bind w.legal .argz .argx .argy
  obtain ⟨_,l⟩:=p.poly b
  obtain ⟨r,a,n,g,⟨R,_,rfl⟩,e⟩:=h.divide b i l w.root
  obtain ⟨H,_,d⟩:=a.presents
  have c:∀t,H.at3 x t z=r (x,t):=by
    intro t;change row H (x,t) z=_
    rw [d]
  apply transfer_derivative cp (grad_y free P x y z) (grad_z free Q z x y)
    (grad_y free H x y z) (grad_y free R x y z) h.root w.root (by exact (c y).symm ▸ n)
    (w.regular_z b cp j)
  intro t
  change H.at3 x t z * _=_
  rw [c]
  exact e (x,t) z

theorem principal_equation (cp:Supremum K) (b:Base S)
    (i:Free S [x,y]) (j:Free S [y,z]) (k:Free S [z,x]) (w:Dep (Gen S [x,y]) z) :
    ∃P:Form K,Defined S P ∧ P.at3 x y z=0 ∧
      P.der .x x y z≠0 ∧ P.der .y x y z≠0 ∧ P.der .z x y z≠0 ∧ Principal S P x y z := by
  have v:=of_dep cp b w
  obtain ⟨n,P,h⟩:=minimal b v
  exact ⟨P,h.legal,h.root,h.regular_x b cp i j v,h.regular_y b cp i k v,h.regular_z b cp i,
    h.principal b i cp⟩
end
end Aperture101.Sundial
