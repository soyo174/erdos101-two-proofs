import PipitTune101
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


theorem Calm.after (h:Calm D F X Y n s t) (v:2*k+1≤n)
    (d:i≠j) (a:i≠o) (m:j≠o)
    (low:Low D F (X j) (Y j) k) (thin:Low D F (X o) (Y o) k):
    ¬Rise D F (X i) (Y i) (k+1):=by
  intro r
  obtain ⟨P,q,x,y,j',i',o',p,w⟩:=
    h.toBoard.freezeJets v d thin r (h.sees _ _ _ d.symm m a)
  obtain ⟨Q,q',x',y',o'',i'',j'',p',w'⟩:=
    h.toBoard.freezeJets v a low r (h.sees _ _ _ a.symm m.symm d)
  have u:=Wren.addPair h.ch h.base (h.five _ _ _ d a m)
    ((q.nest (Gen.sub _ _)).gen (by simp [x,y,i',j',o']))
    ((q'.nest (Gen.sub _ _)).gen (by simp [x',y',i'',j'',o'']))
    p p' (v:=D t) (by grind) (by grind) (h.diff _ _ m)
  apply h.small i j o
  apply rank_transport h.base u (by simp)
  intro i e;apply Gen.has;simp at e ⊢;grind

theorem ColdDrop (q:P.quiet (Gen F (steps D x y k))) (e:P (power D y k)=s*P (power D x k)):
    Pendulum.quiet D s x y P (k+1):=by
  intro i a
  have x₀:∀r,r<k→P (power D x r)=0:=fun _ b=>q (Gen.has _ (inX _ _ _ b))
  have y₀:∀r,r<k→P (power D y r)=0:=fun _ b=>q (Gen.has _ (inY _ _ _ b))
  unfold normal
  by_cases t:i=k
  · subst i;rw [first x₀,first y₀];grind
  rw [iter_nul (x:=x) (fun _ _=>x₀ _ (by omega)),iter_nul (x:=y) (fun _ _=>y₀ _ (by omega))]
  grind

theorem Board.rooted (h:Board D F X Y n s t) (q:k+1≤n) (d:i≠j)
    (r:Rise D F (X j) (Y j) 1)
    (w:¬Low D F (X i) (Y i) k) (u:¬Rise D F (X i) (Y i) (k+1))
    (p:P.quiet (Gen F (steps D (X i) (Y i) k)))
    (e:P (power D (Y i) k)=s*P (power D (X i) k))
    (z:normal D s (X i) (Y i) P (k+1)=0):
    P (power D (X i) k)=0:=by
  obtain ⟨Q,b,x,y,l⟩:=h.jet d r q w
  let a:=P (power D (X i) k)
  let Z:=P.minus Q a
  have o:Z.quiet (Gen F (steps D (X i) (Y i) (k+1))):=by
    refine cover ((p.sub b a).nest (Gen.sub _ _)) ?_ ?_
    · intro m c
      by_cases g:m=k
      · subst m;simp only [Z,Pen.minus,a,x];grind
      exact p.sub b a (Gen.has _ (inX _ _ _ (by omega)))
    intro m c
    by_cases g:m=k
    · subst m;simp only [Z,Pen.minus,a,y];grind
    exact p.sub b a (Gen.has _ (inY _ _ _ (by omega)))
  have n:=scale a (ColdDrop b (s:=s) (by grind)) P
  have j:=Classical.byContradiction u
  have v:normal D s (X i) (Y i) Z (k+1)=0:=by
    unfold normal
    rw [first (fun m c=>o (Gen.has _ (inX _ _ _ c))),first (fun m c=>o (Gen.has _ (inY _ _ _ c))),
      o.dep h.ch (Gen.base _ _) j.1,o.dep h.ch (Gen.base _ _) j.2]
    grind
  rw [n] at v
  unfold a at v;grind

theorem Board.force (h:Board D F X Y n s t) (q:k+1≤n)
    (w:¬Low D F (X i) (Y i) k) (u:Rise D F (X i) (Y i) (k+1)):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) k)) ∧
      P (power D (X i) k)=1 ∧ P (power D (Y i) k)=s ∧
      normal D s (X i) (Y i) P (k+1)=0:=by
  obtain ⟨P,p,x,y,_⟩:=h.edgeJet w
  obtain ⟨Q,b,o⟩:=h.move q u
  have x₀:Q (power D (X i) k)=0:=b (Gen.has _ (inX _ _ _ (by omega)))
  have y₀:Q (power D (Y i) k)=0:=b (Gen.has _ (inY _ _ _ (by omega)))
  have f:Q.quiet (Gen F (steps D (X i) (Y i) k)):=
    b.nest (Gen.down (.self _) (inside (Nat.le_succ _) _ _ _))
  have a:normal D s (X i) (Y i) Q (k+1)≠0:=by
    unfold normal
    rw [first (fun m c=>b (Gen.has _ (inX _ _ _ c))),first (fun m c=>b (Gen.has _ (inY _ _ _ c)))]
    grind
  let z:=normal D s (X i) (Y i) P (k+1)*(normal D s (X i) (Y i) Q (k+1))⁻¹
  refine ⟨P.minus Q z,p.sub f _,?_,?_,?_⟩
  · simp only [Pen.minus,x,x₀];grind
  · simp only [Pen.minus,y,y₀];grind
  rw [scale z (ColdDrop f (s:=s) (by grind))]
  unfold z;rw [Semiring.mul_assoc,Field.inv_mul_cancel a];grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.force