import LatticeCross101
namespace Array101.Lattice
open Lean.Grind Aperture101.Motion
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
open Array101.Pearl
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Ring.intCast Semiring.natCast
variable {K:Type} [Field K] {S:K→Prop} {x y z w i j t u v a b c d f g:K}
  {p q r:K×K→K} {X Y:K→K→K} {n m k:Nat}

def Strip (r:K×K→K) (x y:K) :=∀n:Nat, r (x+n,y)≠0 ∧ r (x+n,y+1)≠0 ∧
    r (x+n,y+2)≠0 ∧ r (x+n,y+4)≠0

theorem Strip.step (h:Strip r x y):Strip r (x+2) y:=by
  intro n
  have u:=h (n+2)
  rw [show x+((n+2:Nat):K)=x+2+n by
    simp only [Semiring.natCast_succ];grind] at u
  exact u

theorem roll (h:Unramified K) (l:Line r X Y) (s:Square r X Y x y)
    (g:Strip r x y):Square r X Y (x+2) y:=by
  have a:=g 0
  have b:=g 1
  have c:=g 2
  have d:=g 4
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at a b c d
  rw [show x+0=x by grind] at a
  rw [show x+(0+1)=x+1 by grind] at b
  rw [show x+(0+1+1)=x+2 by grind] at c
  rw [show x+(0+1+1+1+1)=x+4 by grind] at d
  have p:=s.flip.complete h l.flip b.2.2.1 c.2.1 a.2.2.2 c.2.2.2 d.1 d.2.2.1 d.2.2.2
  refine ⟨s.rl,?_,s.rh,?_⟩
  · rw [show x+2+2=x+4 by grind];exact p.1.flip
  · rw [show x+2+2=x+4 by grind];exact p.2.flip

theorem both_rows (h:Unramified K) (l:Line r X Y) (s:Square r X Y x y)
    (g:Strip r x y) (n:Nat):Square r X Y (x+2*n) y:=by
  induction n generalizing x with
  | zero=>rw [Semiring.natCast_zero,show x+2*0=x by grind];exact s
  | succ n ih=>
    rw [Semiring.natCast_succ,show x+2*((n:K)+1)=x+2+2*n by grind]
    exact ih (roll h l s g) g.step

theorem lattice (h:Unramified K) (l:Line r X Y) (s:Square r X Y x y)
    (g:Strip r x y) (n m:Nat)
    (p:r (x+2*((n:K)+m+1),y+2*m)≠0):
    Hit r X Y (x+2*((n:K)+m+1)) (y+2*m):=by
  have a:=both_rows h l s g (n+1)
  have d:=both_rows h l s g (n+m+m)
  rw [Semiring.natCast_succ] at a
  rw [Semiring.natCast_add,Semiring.natCast_add] at d
  have u:=l.to (u:=2) (v:=2) (t:=(m:K)) a.ll a.rh rfl rfl (by grind) (by grind) p
  have v:=l.to (u:=0-2) (v:=2) (t:=(m:K)) d.rl d.lh (by grind) rfl (by grind) (by grind) p
  have i:=two h
  let z:=x+2*((n:K)+m+1)
  let w:=y+2*m
  have f:=cancel i (show 2*(Y z w-X z w)=0 by unfold z w;grind)
  have k:=cancel i (show 2*(Y z w+X z w)=0 by unfold z w;grind)
  have j:=cancel i (show 2*Y z w=0 by grind)
  exact ⟨p,by unfold z w at *;grind,j⟩

end
end Array101.Lattice
#print axioms Array101.Lattice.lattice
