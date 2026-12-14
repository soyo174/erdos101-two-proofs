import PipitTip101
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

theorem Board.edgeJet (h:Board D F X Y n s t)  (a:¬Low D F (X i) (Y i) k):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) k)) ∧
      P (power D (X i) k)=1 ∧ P (power D (Y i) k)=s ∧
      ∀H:Pen K,H.quiet (Gen F (steps D (X i) (Y i) (k+2)))→H s=0→
      H (normal D s (X i) (Y i) P (k+1))=0-((k+1:Nat):K)*H (D s):=by
  let L:=steps D (X i) (Y i) (k+2)
  let u:=power D (X i) k
  let w:=power D (Y i) k
  have mu:u∈L:=inX _ _ _ (by omega)
  have mw:w∈L:=inY _ _ _ (by omega)
  have mx:power D (X i) (k+1)∈L:=inX _ _ _ (by omega)
  have my:power D (Y i) (k+1)∈L:=inY _ _ _ (by omega)
  let L₀:=steps D (X i) (Y i) k
  have z:L₀⊆L:=inside (by omega) _ _ _
  have j':¬Dep (Gen F (L₀++[u])) w:=by
    intro p
    apply a
    left
    apply Know.dep h.ch (Gen.base _ _)
    refine (Know.of_dep h.ch (Gen.base _ _) p).lift ?_
    apply Gen.into (Gen.base _ _) ((Gen.sub _ _).trans (Gen.sub _ _))
    intro i m
    rcases List.mem_append.mp m with m|m
    · exact Gen.sub _ _ (Gen.has _ m)
    exact Gen.has _ m
  obtain ⟨P,p,b,x⟩:=lift h.ch z mu (fun e=>a (.inr e))
  obtain ⟨Q,q,c,y⟩:=lift h.ch (l:=L₀++[u]) (l':=L) (by
    intro i e
    rcases List.mem_append.mp e with e|e
    · exact z e
    rw [List.mem_singleton] at e;exact e ▸ mu) mw j'
  have z₀:Q.quiet (Gen F L₀):=q.nest (Gen.down (.self _) (by simp [List.subset_def];grind))
  have z₁:Q u=0:=q (Gen.has _ (by simp))
  let R:=P.plus Q (s-P w)
  have rb:R.quiet (Gen F L₀):=p.add z₀ _
  have rx:R u=1:=by simp only [R,Pen.plus,z₁,x];grind
  have ry:R w=s:=by simp only [R,Pen.plus,y];grind
  refine ⟨R,rb,rx,ry,?_⟩
  intro H f g
  unfold normal
  rw [extra (fun m e=>rb (Gen.has _ (inY _ _ _ e))), extra (fun m e=>rb (Gen.has _ (inX _ _ _ e)))]
  rw [ry,rx,D.one]
  have e₀:H (s-P w)=0:=by rw [H.sub,g,f (b (Gen.has _ mw))];grind
  have e (a:K) (m:a∈L):H (R a)=0:=by
    unfold R;rw [show P.plus Q (s-P w) a=P a+(s-P w)*Q a by rfl,H.add,H.mul,e₀,f (b (Gen.has _ m)),f (c (Gen.has _ m))];grind
  rw [H.sub,H.sub,H.mul,H.mul,H.sub,H.mul,e _ my,e _ mx,g,stationary,H.zero]
  grind

structure Drop (D P:Pen K) (F:K→Prop) (X Y:Role→K) (s t:K) (i j:Role) (k:Nat) : Prop where
  fix:P.quiet F
  frozen:∀r:Nat,r≤k→iter D P r s=0 ∧ iter D P r t=0
  star:∀r:Nat,r<k→iter D P r (X i)=0 ∧ iter D P r (X j)=0

theorem Board.water (h:Board D F X Y n s t) (q:k+1≤n)
    (thin:Low D F (X o) (Y o) k) (f:Know (Gen F [s,t,X i,X j,D s,D t]) (X o))
    (p:Drop D P F X Y s t i j k):
    (iter D P k (X o)=0 ∧ iter D P k (Y o)=0) ∧
      P.quiet (Gen F (steps D (X o) (Y o) (k+1))):=by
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
  obtain ⟨u,v⟩:=h.low (by omega) thin (cover p.fix x y) (by grind)
  exact ⟨⟨(first x).trans u,(first y).trans v⟩,cover p.fix
    (fun r a=>by by_cases q:r=k;exact q.symm ▸ u;exact x r (by omega))
    (fun r a=>by by_cases q:r=k;exact q.symm ▸ v;exact y r (by omega))⟩

theorem Board.drip (h:Board D F X Y n s t) (q:k+1≤n) (d:i≠j)
    (p:P.quiet (Gen F (steps D (X i) (Y i) k)))
    (a:P (power D (X i) k)=1) (b:P (power D (Y i) k)=s):
    ∃Q:Pen K,Drop D Q F X Y s t i j k ∧ iter D Q k (X i)=1 ∧ iter D Q k (X j)=0 ∧
      iter D Q (k+1) s*X i + iter D Q (k+1) t=normal D s (X i) (Y i) P (k+1) ∧
      iter D Q (k+1) s*X j + iter D Q (k+1) t=0:=by
  obtain ⟨Q,f,w⟩:=h.relay _ _ d P (p.nest (Gen.sub _ _))
  have rx:∀r,r<k→Q (power D (X i) r)=0:=fun r e=>
    (w _ (by omega:r≤n)).1.trans (p (Gen.has _ (inX _ _ _ e)))
  have ry:∀r,r<k→Q (power D (Y i) r)=0:=fun r e=>
    (w _ (by omega:r≤n)).2.1.trans (p (Gen.has _ (inY _ _ _ e)))
  have u:iter D Q k (X i)=1:=(first rx).trans ((w k (by omega)).1.trans a)
  have v:iter D Q k (Y i)=s:=(first ry).trans ((w k (by omega)).2.1.trans b)
  have jx (r:Nat) (e:r≤k+1):iter D Q r (X j)=0:=iter_nul (fun m l=>(w _ (by omega)).2.2.1)
  have jy (r:Nat) (e:r≤k+1):iter D Q r (Y j)=0:=iter_nul (fun m l=>(w _ (by omega)).2.2.2)
  refine ⟨Q,⟨f,?_,?_⟩,u,jx k (by omega),?_,?_⟩
  · intro r e
    apply Pen.freeze _ (h.col i) (h.col j) (h.diff _ _ d)
    · by_cases a:r=k
      · subst r;grind
      rw [iter_nul (x:=Y i) (fun m l=>ry m (by omega)),iter_nul (x:=X i) (fun m l=>rx m (by omega))]
      grind
    rw [jx _ (by omega),jy _ (by omega)];grind
  · intro r e
    exact ⟨iter_nul (fun m l=>rx m (by omega)),jx r (by omega)⟩
  · have l:=(iter D Q (k+1)).along (h.col i)
    rw [iter_same (fun m e=>(w _ (by omega:m≤n)).1),
        iter_same (fun m e=>(w _ (by omega:m≤n)).2.1)] at l
    unfold normal;grind
  have l:=(iter D Q (k+1)).along (h.col j)
  rw [jx _ (by omega),jy _ (by omega)] at l
  grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.drip