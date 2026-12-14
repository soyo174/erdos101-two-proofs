import PipitFork101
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


theorem add_last (b:Base F) (f:Free F l) (g:¬Dep (Gen F l) x):Free F (l++[x]):=
  Pendulum.joint b f (.cons g .nil)

theorem remove_last (b:Base F) (f:Free F (l++[x])):¬Dep (Gen F l) x:=by
  have e:Free (Gen F l) [x]:=(split_rank b f).2
  cases e with | cons a _=>exact a

theorem Flap.rest (p:Flap D P F X Y s t i j 2) (b:D.stable F)
    (f:Know (Gen F [s,t,X i,X j,D s,D t]) z) (e:D z=0):
    (iter D P 1).quiet (Gen F [s,t,X i,X j,z]):=by
  obtain ⟨x,_,y,_,a,c⟩:=p.still 0 (by decide)
  obtain ⟨x',_,y',_,a',c'⟩:=p.still 1 (by decide)
  have u:iter D P 0 (D s)=0:=(shift a).trans a'
  have v:iter D P 0 (D t)=0:=(shift c).trans c'
  have z₀:iter D P 0 z=0:=f _ ((calm p.quiet b 0).gen (by simp [x,y,a,c,u,v]))
  have z₁:iter D P 1 z=0:=by
    rw [←shift z₀,e];exact Pen.zero _
  exact (calm p.quiet b 1).gen (by simp [x',y',a',c',z₁])

theorem Board.rinse (h:Board D F X Y n s t) (q:2≤n) (d:i≠j)
    (u:Rise D F (X i) (Y i) 2) (v:Rise D F (X j) (Y j) 2)
    (a:Free F [s,t,X i,X j]) (f:Know (Gen F [s,t,X i,X j,D s,D t]) z) (e:D z=0):
    Dep (Gen F [s,t,X i,X j]) z:=by
  obtain ⟨P,p⟩:=h.flap q u d
  obtain ⟨Q,p'⟩:=h.flap q v d.symm
  have f':Know (Gen F [s,t,X j,X i,D s,D t]) z:=f.lift (Gen.down (.self _) (by simp [List.subset_def]))
  have b: (iter D Q 1).quiet (Gen F [s,t,X i,X j,z]):=
    (p'.rest h.stable f' e).nest (Gen.down (.self _) (by simp [List.subset_def]))
  apply Classical.byContradiction
  intro ne
  have g:=Wren.addPair h.ch h.base (add_last h.base a ne)
    (p.rest h.stable f e) b p.turn.1 p'.turn.1 p.turn.2 p'.turn.2 (h.diff _ _ d.symm)
  refine remove_last (l:=[s,t,X i,X j,D s,D t]) h.base ?_ (f.dep h.ch (Gen.base _ _))
  apply rank_transport h.base g (by simp)
  intro i m;apply Gen.has;simp at m ⊢;grind

theorem Board.valve (h:Board D F X Y n s t) (q:1≤n) (d:i≠j)
    (f:Know (Gen F [s,t,X i,X j]) z) (e:D z=0)
    (u:Free (Gen F [X i,Y i]) [D (X i),D (Y i)]) (a b:K):
    ∃P:Pen K,P.quiet F ∧ P (X i)=a ∧ P (Y i)=b ∧ P (X j)=0 ∧ P (Y j)=0 ∧ P z=0:=by
  obtain ⟨L,M,l,m,g,g',r,r'⟩:=directions h.ch (Gen.base _ _) u
  let N:Pen K:=(L.times a).plus M b
  have nq:N.quiet (Gen F [X i,Y i]):=(l.times a).add m b
  obtain ⟨P,p,w⟩:=h.relay i j d N (nq.nest (Gen.sub _ _))
  obtain ⟨x,y,x',y'⟩:=w 0 (Nat.zero_le _)
  obtain ⟨c,k,c',k'⟩:=w 1 q
  simp only [power] at x y x' y' c k c' k'
  rw [nq (Gen.has _ (by simp))] at x y
  have j:=P.freeze (h.col i) (h.col j) (h.diff _ _ d) (by grind) (by grind)
  have t:=f _ (p.gen (by simp [j.1,j.2,x,x']))
  refine ⟨iter D P 1,calm p h.stable _,?_,?_,?_,?_,?_⟩
  · simp only [iter,Pen.bracket,c,x,D.zero,N,Pen.plus,Pen.times,g,r];grind
  · simp only [iter,Pen.bracket,k,y,D.zero,N,Pen.plus,Pen.times,g',r'];grind
  · simp only [iter,Pen.bracket,c',x',D.zero];grind
  · simp only [iter,Pen.bracket,k',y',D.zero];grind
  simp only [iter,Pen.bracket,e,t,D.zero,P.zero];grind

theorem Board.clean (h:Board D F X Y n s t) (q:1≤n) (d:i≠j)
    (f:Know (Gen F [s,t,X i,X j]) z) (e:D z=0)
    (u:Free (Gen F [X i,Y i]) [D (X i),D (Y i)])
    (v:Free (Gen F [X j,Y j]) [D (X j),D (Y j)]):Dep F z:=by
  apply Know.dep h.ch h.base
  intro P p
  have f':Know (Gen F [s,t,X j,X i]) z:=f.lift (Gen.down (.self _) (by simp [List.subset_def]))
  obtain ⟨Q,b,g,r,x,y,a⟩:=h.valve q d f e u (P (X i)) (P (Y i))
  obtain ⟨H,b',g',r',x',y',a'⟩:=h.valve q d.symm f' e v (P (X j)) (P (Y j))
  let L:Pen K:=(P.minus Q 1).minus H 1
  have l:L.quiet F:=(p.sub b 1).sub b' 1
  have i₁:L (X i)=0 ∧ L (Y i)=0 ∧ L (X j)=0 ∧ L (Y j)=0:=by
    simp only [L,Pen.minus,g,r,x,y,g',r',x',y'];grind
  have g₀:=L.freeze (h.col i) (h.col j) (h.diff _ _ d) (by grind) (by grind)
  have g₁:=f _ (l.gen (by simp [i₁.1,i₁.2.2.1,g₀.1,g₀.2]))
  simp only [L,Pen.minus,a,a'] at g₁;grind
end
end Array101.Pipit
#print axioms Array101.Pipit.Board.clean