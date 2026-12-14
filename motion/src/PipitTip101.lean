import PipitFixed101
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


theorem extra (b:∀j,j<k→P (power D x j)=0):
    iter D P (k+1) x=P (power D x (k+1))-((k+1:Nat):K)*D (P (power D x k)):=by
  induction k generalizing P with
  | zero=>simp only [iter,power,Pen.bracket,Semiring.natCast_succ,Semiring.natCast_zero];grind
  | succ k ih=>
    rw [iter,ih]
    · simp only [Pen.bracket,power_next,b _ (Nat.lt_succ_self _),D.zero,D.sub]
      rw [Semiring.natCast_succ (k+1)]
      grind
    intro j h
    simp only [Pen.bracket,power_next,b _ (by omega: j<k+1),b _ (by omega:j+1<k+1),D.zero];grind

theorem stationary (m:Nat) (P:Pen K):P (m:K)=0:=by
  induction m with
  | zero=>rw [Semiring.natCast_zero,P.zero]
  | succ m h=>rw [Semiring.natCast_succ,P.add,P.one,h];grind

theorem Board.cold (h:Board D F X Y n s t) (d:i≠j) (v:Rise D F (X j) (Y j) 1)
    (l:k+1≤n):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) (k+2))) ∧ P s=0 ∧ P (D s)≠0:=by
  obtain ⟨Q,b,z⟩:=h.move (by omega:1≤n) v
  obtain ⟨P,a,g⟩:=h.relay _ _ d.symm Q (b.nest (Gen.sub _ _))
  have q:=cover (k:=k+2) a (fun m e=>(g m (by omega)).2.2.1)
    (fun m e=>(g m (by omega)).2.2.2)
  have b₀:Q.quiet (Gen F [X j,Y j]):=b
  obtain ⟨x,y,w,u⟩:=g 0 (by omega)
  obtain ⟨x',y',w',u'⟩:=g 1 (by omega)
  simp only [power] at x y w u x' y' w' u' z
  rw [b₀ (Gen.has _ (by simp))] at x y
  have c:=P.freeze (h.col i) (h.col j) (h.diff _ _ d) (by grind) (by grind)
  refine ⟨P,q,c.1,?_⟩
  have o (r:Role):D (Y r)=s*D (X r)+D s*X r+D t:=by rw [D.along (h.col r)];grind
  have m:=P.secondary (o i)
  have m':=P.secondary (o j)
  grind

theorem Board.jet (h:Board D F X Y n s t) (d:i≠j) (v:Rise D F (X j) (Y j) 1)
    (l:k+1≤n) (a:¬Low D F (X i) (Y i) k):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) k)) ∧
      P (power D (X i) k)=1 ∧ P (power D (Y i) k)=s ∧
      normal D s (X i) (Y i) P (k+1)≠0:=by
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
  unfold normal
  rw [extra (fun m e=>rb (Gen.has _ (inY _ _ _ e))), extra (fun m e=>rb (Gen.has _ (inX _ _ _ e)))]
  intro bad
  rw [ry,rx,D.one] at bad
  obtain ⟨H,f,g,j⟩:=h.cold d v l
  have e₀:H (s-P w)=0:=by rw [H.sub,g,f (b (Gen.has _ mw))];grind
  have e (a:K) (m:a∈L):H (R a)=0:=by
    unfold R;rw [show P.plus Q (s-P w) a=P a+(s-P w)*Q a by rfl,H.add,H.mul,e₀,f (b (Gen.has _ m)),f (c (Gen.has _ m))];grind
  have z' := congrArg H.fn bad
  rw [H.sub,H.sub,H.mul,H.mul,H.sub,H.mul,e _ my,e _ mx,g,stationary, H.zero] at z'
  have ng:=h.ch (k+1) (by omega)
  grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.jet