import PipitBase101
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


theorem Board.orthogonal (h:Board D F X Y n s t) (i:Role) (l:k≤n+1)
    (u:Gen F (steps D (X i) (Y i) k) a) (v:Gen F (steps D (X i) (Y i) k) b)
    (e:b=s*a):a=0 ∧ b=0:=by
  obtain ⟨P,q,j⟩:=h.slope i l
  have f:=P.mul s a
  rw [← e,q v,q u] at f
  grind

theorem Board.low (h:Board D F X Y n s t) (r:k≤n)
    (a:Low D F (X i) (Y i) k) (m:P.quiet (Gen F (steps D (X i) (Y i) k)))
    (e:P (power D (Y i) k)=s*P (power D (X i) k)):
    P (power D (X i) k)=0 ∧ P (power D (Y i) k)=0:=by
  by_cases u:Dep (Gen F (steps D (X i) (Y i) k)) (power D (X i) k)
  · have b:=m.dep h.ch (Gen.base _ _) u
    exact ⟨b,by grind⟩
  have v:=Or.resolve_right a u
  obtain ⟨Q,b,c,j⟩:=lift h.ch (inside (Nat.le_succ k) _ _ _) (inX _ _ _ (Nat.lt_succ_self k)) u
  have z:P (power D (Y i) k)-P (power D (X i) k)*Q (power D (Y i) k)=0:=by
    refine Pen.quiet.dep ((m.sub b _).gen ?_) h.ch (Gen.base _ _) v
    intro k' u';simp at u'
    simp only [Pen.minus];grind
  have x:=c (Gen.has _ (inX _ _ _ (Nat.lt_succ_self k)))
  have y:=c (Gen.has _ (inY _ _ _ (Nat.lt_succ_self k)))
  have bad:Q (power D (Y i) k)≠s:=by
    intro eq
    have g:=h.orthogonal i (Nat.succ_le_succ r) x y (by grind)
    grind
  grind

theorem Board.move (h:Board D F X Y n s t) (l:k≤n) (r:Rise D F (X i) (Y i) k):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) k)) ∧
      P (power D (Y i) k)≠s*P (power D (X i) k):=by
  obtain ⟨z,u,n'⟩:∃z:K,(z=power D (X i) k∨z=power D (Y i) k) ∧
      ¬Dep (Gen F (steps D (X i) (Y i) k)) z:=by
    apply Classical.byContradiction
    intro no
    exact r ⟨Classical.byContradiction fun d=>no ⟨_,.inl rfl,d⟩,
      Classical.byContradiction fun d=>no ⟨_,.inr rfl,d⟩⟩
  have m:z∈steps D (X i) (Y i) (k+1):=u.elim
    (fun j=>j.symm ▸ inX D (X i) (Y i) (Nat.lt_succ_self k))
    (fun j=>j.symm ▸ inY D (X i) (Y i) (Nat.lt_succ_self k))
  obtain ⟨P,b,c,j⟩:=lift h.ch (inside (Nat.le_succ k) _ _ _) m n'
  refine ⟨P,b,fun e=>?_⟩
  have x:=c (Gen.has _ (inX _ _ _ (Nat.lt_succ_self k)))
  have y:=c (Gen.has _ (inY _ _ _ (Nat.lt_succ_self k)))
  have g:=h.orthogonal i (Nat.succ_le_succ l) x y e
  grind

structure Flap (D P:Pen K) (F:K→Prop) (X Y:Role→K) (s t:K) (i j:Role) (k:Nat):Prop where
  quiet:P.quiet F
  still:∀m,m<k→iter D P m (X i)=0 ∧ iter D P m (Y i)=0 ∧
    iter D P m (X j)=0 ∧ iter D P m (Y j)=0 ∧ iter D P m s=0 ∧ iter D P m t=0
  last:iter D P k s≠0 ∧ iter D P k t+X j*iter D P k s=0

theorem Board.flap (h:Board D F X Y n s t) (l:k≤n) (r:Rise D F (X i) (Y i) k) (d:i≠j):
    ∃P:Pen K,Flap D P F X Y s t i j k:=by
  obtain ⟨Q,b,c⟩:=h.move l r
  obtain ⟨P,a,g⟩:=h.relay i j d Q (b.nest (Gen.sub _ _))
  have ux:∀m,m<k→P (power D (X i) m)=0:=fun m e=>
    (g m (by omega)).1.trans (b (Gen.has _ (inX _ _ _ e)))
  have uy:∀m,m<k→P (power D (Y i) m)=0:=fun m e=>
    (g m (by omega)).2.1.trans (b (Gen.has _ (inY _ _ _ e)))
  have vx:∀m,m≤k→iter D P m (X j)=0:=fun m e=>
    iter_nul (fun v u=>(g v (by omega)).2.2.1)
  have vy:∀m,m≤k→iter D P m (Y j)=0:=fun m e=>
    iter_nul (fun v u=>(g v (by omega)).2.2.2)
  refine ⟨P,a,?_,?_⟩
  · intro m e
    have x:iter D P m (X i)=0:=iter_nul (fun v u=>ux v (by omega))
    have y:iter D P m (Y i)=0:=iter_nul (fun v u=>uy v (by omega))
    have x':=vx m (by omega)
    have y':=vy m (by omega)
    exact ⟨x,y,x',y',(iter D P m).freeze (h.col i) (h.col j) (h.diff _ _ d) (by grind) (by grind)⟩
  have p:=(iter D P k).along (h.col i)
  have q:=(iter D P k).along (h.col j)
  rw [first ux,first uy,(g k l).1,(g k l).2.1] at p
  rw [vx k (Nat.le_refl k),vy k (Nat.le_refl k)] at q
  grind

end
end Array101.Pipit

#print axioms Array101.Pipit.Board.flap