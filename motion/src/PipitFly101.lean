import PipitEnd101
namespace Array101.Pipit
open Lean.Grind Classical
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Motion
open Aperture101.Meridian (Role)
open Array101.Swift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K : Type} [Field K] {F S T U : K→Prop} {x y z w a b c d e h r s t u v : K}
  {l l' : List K}

open Aperture101.Motion.Pendulum
variable {P Q H D:Pen K} {X Y:Role→K} {m n k:Nat} {i j o:Role}


theorem Board.dripStar (h:Board D F X Y n s t)
    (f:Sight F D s t (X i) (X j) (X o))
    (p:Drop D P F X Y s t i j k):
    P.quiet (Gen F (steps D (X o) (Y o) k)) ∧
    P (power D (Y o) k)=s*P (power D (X o) k) ∧
    iter D P k (X o)=P (power D (X o) k):=by
  have e (r:Nat) (a:r<k):iter D P r (X o)=0 ∧ iter D P r (Y o)=0:=by
    obtain ⟨m,n⟩:=p.frozen r (by omega)
    obtain ⟨x,y⟩:=p.star r a
    obtain ⟨u,v⟩:=p.frozen (r+1) a
    have z:=f _ ((calm p.fix h.stable r).gen (by simp [m,n,x,y,shift m,shift n,u,v]))
    have l:=(iter D P r).along (h.col o)
    exact ⟨z,by grind⟩
  have x:=uncover (fun r a=>(e r a).1)
  have y:=uncover (fun r a=>(e r a).2)
  obtain ⟨a,b⟩:=p.frozen k (Nat.le_refl _)
  have l:=(iter D P k).along (h.col o)
  rw [first x,first y] at l
  exact ⟨cover p.fix x y,by grind,first x⟩

theorem Calm.wave (h:Calm D F X Y n s t) (q:k+1≤n)
    (w:¬Low D F (X i) (Y i) k) (u:Rise D F (X i) (Y i) (k+1)) (o:Role):
    ¬Low D F (X o) (Y o) k ∧ Rise D F (X o) (Y o) (k+1):=by
  by_cases e:i=o
  · subst o;exact ⟨w,u⟩
  obtain ⟨j,d,m⟩:=spare i o
  obtain ⟨P,p,x,y,r⟩:=h.toBoard.force q w u
  obtain ⟨Q,g,a,b,t₀,t₁⟩:=h.toBoard.drip q d p x y
  obtain ⟨f,l,c⟩:=h.toBoard.dripStar (h.sees i j o d e m.symm) g
  obtain ⟨v,v'⟩:=g.frozen k (Nat.le_refl _)
  have z:=h.diff _ _ d
  have vs:iter D Q (k+1) s=0:=by grind
  have vt:iter D Q (k+1) t=0:=by grind
  have neq:Q (power D (X o) k)≠0:=by
    intro bad
    have j:=(h.sees o j i m (Ne.symm e) d.symm).test (calm g.fix h.stable k)
      (by simp [v,v',c,bad,b,shift v,shift v',vs,vt])
    rw [a] at j;grind
  have wide:¬Low D F (X o) (Y o) k:=fun a=>neq (h.toBoard.low (by omega) a f l).1
  refine ⟨wide,?_⟩
  apply Classical.byContradiction
  intro stopped
  apply neq
  apply h.toBoard.rooted q m (h.start _) wide stopped f l
  unfold normal
  have j:=(iter D Q (k+1)).along (h.col o)
  grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Calm.wave