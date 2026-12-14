import PipitFlight101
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


theorem shift (z:iter D P k x=0):iter D P k (D x)=iter D P (k+1) x:=by
  rw [next];simp only [Pen.bracket,z,D.zero];grind

theorem Flap.turn (u:Flap D P F X Y s t i j (k+1)):
    iter D P k (D s)≠0 ∧ iter D P k (D t)+X j*iter D P k (D s)=0:=by
  obtain ⟨_,_,_,_,a,b⟩:=u.still k (Nat.lt_succ_self _)
  rw [shift a,shift b]
  exact u.last

theorem Board.six (h:Board D F X Y n s t) (d:i≠j) (l:1≤n)
    (u:Rise D F (X i) (Y i) 1) (v:Rise D F (X j) (Y j) 1)
    (f:Free F [s,t,X i,X j]):
    Free F [s,t,X i,X j,D s,D t]:=by
  obtain ⟨P,p⟩:=h.flap l u d
  obtain ⟨Q,q⟩:=h.flap l v d.symm
  obtain ⟨x,_,y,_,a,b⟩:=p.still 0 (Nat.lt_succ_self _)
  obtain ⟨y',_,x',_,a',b'⟩:=q.still 0 (Nat.lt_succ_self _)
  simp only [iter] at x y a b x' y' a' b'
  exact Wren.addPair h.ch h.base f
    (p.quiet.gen (by simp [x,y,a,b])) (q.quiet.gen (by simp [x',y',a',b']))
    p.turn.1 q.turn.1 p.turn.2 q.turn.2 (h.diff _ _ d.symm)

theorem Board.last (h:Board D F X Y n s t) (l:k+1≤n)
    (narrow:Low D F (X o) (Y o) k)
    (u:Flap D P F X Y s t i j (k+1))
    (f:Free F [s,t,X i,X j,D s,D t])
    (no:¬Free F [s,t,X i,X j,D s,D t,X o]):
    iter D P k (X o)=0:=by
  have z:∀m,m<k→iter D P m (X o)=0 ∧ iter D P m (Y o)=0:=by
    intro m e
    obtain ⟨x,_,y,_,a,b⟩:=u.still m (by omega)
    obtain ⟨_,_,_,_,a',b'⟩:=u.still (m+1) (by omega)
    have c:iter D P m (D s)=0:=(shift a).trans a'
    have g:iter D P m (D t)=0:=(shift b).trans b'
    have vx:iter D P m (X o)=0:=Classical.byContradiction fun e=>
      no (Wren.extend h.ch h.base f ((calm u.quiet h.stable m).gen (by simp [x,y,a,b,c,g])) e)
    have vy:=(iter D P m).along (h.col o)
    exact ⟨vx,by grind⟩
  obtain ⟨_,_,_,_,a,b⟩:=u.still k (Nat.lt_succ_self _)
  have x:=uncover (fun r e=>(z r e).1)
  have y:=uncover (fun r e=>(z r e).2)
  have e:=(iter D P k).along (h.col o)
  rw [first x,first y] at e
  rw [first x]
  exact (h.low (by omega) narrow (cover u.quiet x y) (by grind)).1

theorem Board.seven (h:Board D F X Y n s t) (d:i≠j)
    (l:k+1≤n) (u:Rise D F (X i) (Y i) 1) (v:Rise D F (X j) (Y j) 1)
    (u':Rise D F (X i) (Y i) (k+1)) (v':Rise D F (X j) (Y j) (k+1))
    (narrow:Low D F (X o) (Y o) k)
    (f:Free F [s,t,X o,X i,X j]):
    Free F [s,t,D s,D t,X o,X i,X j]:=by
  apply Classical.byContradiction
  intro no
  have a:Free F [s,t,X i,X j,X o]:=by
    apply rank_transport h.base f (by simp)
    intro i m;apply Gen.has;simp at m ⊢;grind
  have a':Free F [s,t,X j,X i,X o]:=by
    apply rank_transport h.base f (by simp)
    intro i m;apply Gen.has;simp at m ⊢;grind
  obtain ⟨P,p⟩:=h.flap l u' d
  obtain ⟨Q,q⟩:=h.flap l v' d.symm
  have six:=h.six d (by omega) u v (split_rank (l:=[s,t,X i,X j]) (r:=[X o]) h.base a).1
  have six':=h.six d.symm (by omega) v u (split_rank (l:=[s,t,X j,X i]) (r:=[X o]) h.base a').1
  have z:=h.last l narrow p six (by
    intro m;apply no;apply rank_transport h.base m (by simp)
    intro i e;apply Gen.has;simp at e ⊢;grind)
  have z':=h.last l narrow q six' (by
    intro m;apply no;apply rank_transport h.base m (by simp)
    intro i e;apply Gen.has;simp at e ⊢;grind)
  obtain ⟨x,_,y,_,a₀,b₀⟩:=p.still k (Nat.lt_succ_self _)
  obtain ⟨y',_,x',_,a₁,b₁⟩:=q.still k (Nat.lt_succ_self _)
  have plus:=Wren.addPair h.ch h.base f
    ((calm p.quiet h.stable k).gen (by simp [x,y,z,a₀,b₀]))
    ((calm q.quiet h.stable k).gen (by simp [x',y',z',a₁,b₁]))
    p.turn.1 q.turn.1 p.turn.2 q.turn.2 (h.diff _ _ d.symm)
  apply no
  apply rank_transport h.base plus (by simp)
  intro i m;apply Gen.has;simp at m ⊢;grind

theorem seven (ch:Unramified K) (b:Base F) (r:Relay D F X Y n)
    (col:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (pos:∀i,Free F [X i,Y i]) (a:D.stable F)
    (nn:2*(k+1)≤n) (_d₁:i≠j) (_d₂:i≠o) (d₃:j≠o) (u:Low D F (X i) (Y i) k)
    (f:Free F [s,t,X i,X j,X o]) :
    Free F [s,t,D s,D t,X i,X j,X o]:=by
  have h:Board D F X Y n s t:=⟨ch,b,r,col,d,pos,a⟩
  exact h.seven d₃ (by omega) (rises ch b r col d gain j (pos _) a (by omega))
    (rises ch b r col d gain o (pos _) a (by omega)) (rises ch b r col d gain j (pos _) a nn)
    (rises ch b r col d gain o (pos _) a nn) u f

end
end Array101.Pipit

#print axioms Array101.Pipit.seven