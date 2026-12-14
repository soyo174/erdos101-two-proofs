import ApertureCask101
/- Simultaneous arbitrary specialization at an independent tuple. Only the selected denominators must survive. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Sundial (Coeff Series RingOf)
variable {P:List (K×K)} {r₀ s₀ t₀:K} {φ:K×K→K}

inductive Braid (S:K→Prop) (P:List (K×K)):K→K→Prop
  | lit {a:K}: S a → Braid S P a a
  | atom {a b:K}: (a,b)∈P → Braid S P a b
  | sub {a b c d:K}: Braid S P a b → Braid S P c d → Braid S P (a-c) (b-d)
  | mul {a b c d:K}: Braid S P a b → Braid S P c d → Braid S P (a*c) (b*d)

def Fib (S:K→Prop) (P:List (K×K)) (f:Bool→K):=Braid S P (f true) (f false)
theorem fiber_ring (s:Base S) (P:List (K×K)):RingOf (Fib S P):=
  ⟨.lit s.zero,.lit s.one,fun {_ _} a b=>Braid.sub a b,fun {_ _} a b=>Braid.mul a b⟩

theorem Braid.in_base (g:Braid S P x y) : Gen S (P.map Prod.fst) x:=by
  induction g with
  | lit h=>exact Gen.sub _ _ h
  | atom h=>exact Gen.has _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  | sub _ _ u v=>exact (Gen.base _ _).sub u v
  | mul _ _ u v=>exact (Gen.base _ _).mul u v

theorem Braid.eq_lit (g:Braid S [] x y) : x=y:=by
  induction g with
  | lit _=>rfl
  | atom a=>simp at a
  | sub _ _ u v=>rw [u,v]
  | mul _ _ u v=>rw [u,v]

theorem Braid.linearize (s:Base S) (g:Braid S ((u,v)::P) x y):
    ∃f:Bool→K→K,Series (Fib S P) f ∧ f true u=x ∧ f false v=y:=by
  induction g with
  | @lit c a=>exact ⟨_,Series.const (r:=fun _=>c) (B:=Fib S P) (.lit a),rfl,rfl⟩
  | @atom a b h=>
    rcases List.mem_cons.mp h with e|e
    · cases e;exact ⟨_,Series.variableZ (fiber_ring s P),rfl,rfl⟩
    exact ⟨_,Series.const (r:=fun i=>if i then a else b) (B:=Fib S P) (.atom e),rfl,rfl⟩
  | sub _ _ h t=>
    obtain ⟨f,m,a,b⟩:=h
    obtain ⟨g,n,c,d⟩:=t
    exact ⟨_,m.sub n,by simp [a,c],by simp [b,d]⟩
  | mul _ _ h t=>
    obtain ⟨f,m,a,b⟩:=h
    obtain ⟨g,n,c,d⟩:=t
    exact ⟨_,m.mul n (fiber_ring s P),by simp [a,c],by simp [b,d]⟩

theorem Braid.vanish (s:Base S) (u:Free S (P.map Prod.fst)) (m:Braid S P x y) (h:x=0):y=0:=by
  induction P generalizing x y with
  | nil=>rw [←m.eq_lit,h]
  | cons p P ih=>
    obtain ⟨a,b⟩:=p
    let l:=P.map Prod.fst
    have r:=rank_transport s u (r:=l++[a]) (by simp [l])
      (fun i h=>Gen.has _ (by simp [l] at h ⊢;grind))
    obtain ⟨v,q⟩:=split_rank (l:=l) (r:=[a]) s r
    cases q with
    | cons z _=>
      obtain ⟨f,⟨_,d⟩,c,e⟩:=m.linearize s
      exact e.symm.trans (d.rigid (fiber_ring s P) (Gen.base S l) (t:=true)
        (fun _ p=>Braid.in_base p) (fun _ p q w=>by cases w;exact ih v p q;exact q)
        z (c.trans h) false b)

theorem Braid.through (f:Coeff S φ) (g:Braid S P x z) (h:Braid S P y w):
    Braid S P (φ (x,y)) (φ (z,w)):=by
  induction f with
  | lit h=>exact .lit h
  | fst=>exact g
  | snd=>exact h
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.mul b

theorem Braid.add (s:Base S) (f:Braid S P x z) (g:Braid S P y w):
    Braid S P (x+y) (z+w):=by
  rw [show x+y=x-(0-y) by grind,show z+w=z-(0-w) by grind]
  exact f.sub ((Braid.lit s.zero).sub g)

def Stay (S:K→Prop) (P:List (K×K)) (x y:K):=
  ∃a b:K,Braid S P a b ∧ a≠0 ∧ b≠0 ∧ Braid S P (x*a) (y*b)

theorem Braid.stay (s:Base S) (h:Braid S P x y):Stay S P x y:=
  ⟨1,1,.lit s.one,Ne.symm Field.zero_ne_one,Ne.symm Field.zero_ne_one,
    by simpa only [Semiring.mul_one] using h⟩

theorem Stay.sub (h:Stay S P x y) (q:Stay S P z w):Stay S P (x-z) (y-w):=by
  obtain ⟨a,b,p,r,t,m⟩:=h
  obtain ⟨c,d,u,l,v,g⟩:=q
  refine ⟨_,_,p.mul u,by grind,by grind,?_⟩
  rw [show (x-z)*(a*c)=x*a*c-z*c*a by grind,show (y-w)*(b*d)=y*b*d-w*d*b by grind]
  exact (m.mul u).sub (g.mul p)

theorem Stay.mul (h:Stay S P x y) (q:Stay S P z w):Stay S P (x*z) (y*w):=by
  obtain ⟨a,b,p,r,t,m⟩:=h
  obtain ⟨c,d,u,l,v,g⟩:=q
  refine ⟨_,_,p.mul u,by grind,by grind,?_⟩
  rw [show x*z*(a*c)=x*a*(z*c) by grind,show y*w*(b*d)=y*b*(w*d) by grind]
  exact m.mul g

theorem Stay.conclude (s:Base S) (u:Free S (P.map Prod.fst)) (h:Stay S P x y)
    (q:Stay S P z w) (a:x=z):y=w:=by
  obtain ⟨b,c,_,_,g,m⟩:=h.sub q
  have:=m.vanish s u (by grind)
  grind

end
end Aperture101.Motion
