import PipitEdge101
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


theorem Board.heat (h:Board D F X Y n s t) (q:k+1≤n)
    (v:Rise D F (X j) (Y j) 1) (d:i≠j) (e:o≠j)
    (wide:¬Low D F (X i) (Y i) k) (thin:Low D F (X o) (Y o) k)
    (f:Know (Gen F [s,t,X i,X j,D s,D t]) (X o)):
    Rise D F (X o) (Y o) (k+1):=by
  obtain ⟨P,b,x,y,m⟩:=h.jet d v q wide
  obtain ⟨Q,g,_,_,u,l⟩:=h.drip q d b x y
  obtain ⟨_,c⟩:=h.water q thin f g
  intro r
  have w:=(iter D Q (k+1)).along (h.col o)
  rw [first (fun m a=>c (Gen.has _ (inX _ _ _ a))),
    first (fun m a=>c (Gen.has _ (inY _ _ _ a))),
    c.dep h.ch (Gen.base _ _) r.1,c.dep h.ch (Gen.base _ _) r.2] at w
  have t:=h.diff _ _ e
  grind

theorem Board.pulse (h:Board D F X Y n s t) (q:k+1≤n) (d:i≠j)
    (thin:Low D F (X o) (Y o) k) (wide:¬Low D F (X i) (Y i) k)
    (f:Know (Gen F [s,t,X i,X j,D s,D t]) (X o)):
    ∃P:Pen K,P.quiet F ∧ P s=0 ∧ P t=0 ∧ P (X i)=1 ∧ P (X j)=0 ∧ P (X o)=0 ∧
      ∀H:Pen K,H.quiet (Gen F (steps D (X i) (Y i) (k+2)))→H s=0→
        H (P (D s)*X i + P (D t))=0-((k+1:Nat):K)*H (D s):=by
  obtain ⟨P,b,x,y,m⟩:=h.edgeJet wide
  obtain ⟨Q,g,r,z,u,_⟩:=h.drip q d b x y
  obtain ⟨⟨c,_⟩,_⟩:=h.water q thin f g
  obtain ⟨a,a'⟩:=g.frozen k (Nat.le_refl _)
  refine ⟨iter D Q k,calm g.fix h.stable _,a,a',r,z,c,?_⟩
  intro H l w
  rw [shift a,shift a',u]
  exact m _ l w

theorem struck (q:∀v,v≤m+n→P (power D x v)=0):
    iter D P n (power D x m)=0:=by
  apply iter_nul
  intro j b
  have u (j:Nat):power D (power D x m) j=power D x (m+j):=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [←power_next,ih,power_next,Nat.add_assoc]
  rw [u];exact q _ (by omega)

theorem Board.freezeJets (h:Board D F X Y n s t) (q:2*k+1≤n) (d:j≠i)
    (thin:Low D F (X o) (Y o) k) (v:Rise D F (X j) (Y j) (k+1))
    (f:Know (Gen F [s,t,X i,X j,D s,D t]) (X o)):
    ∃P:Pen K,P.quiet (Gen F (steps D (X i) (Y i) (k+2))) ∧
      P s=0 ∧ P t=0 ∧ P (X i)=0 ∧ P (X j)=0 ∧ P (X o)=0 ∧
      P (D s)≠0 ∧ P (D s)*X i+P (D t)=0:=by
  obtain ⟨T,b,c⟩:=h.move (by omega:k+1≤n) v
  obtain ⟨P,a,g⟩:=h.relay j i d T (b.nest (Gen.sub _ _))
  have ix(r:Nat)(e:r≤n):iter D P r (X i)=0:=iter_nul (fun _ b=>(g _ (Nat.le_trans b e)).2.2.1)
  have iy(r:Nat)(e:r≤n):iter D P r (Y i)=0:=iter_nul (fun _ b=>(g _ (Nat.le_trans b e)).2.2.2)
  have jx:∀r,r<k+1→P (power D (X j) r)=0:=fun r l=>
    (g _ (by omega:r≤n)).1.trans (b (Gen.has _ (inX _ _ _ l)))
  have jy:∀r,r<k+1→P (power D (Y j) r)=0:=fun r l=>
    (g _ (by omega:r≤n)).2.1.trans (b (Gen.has _ (inY _ _ _ l)))
  have x(r:Nat)(e:r≤k):iter D P r (X j)=0:=iter_nul (fun _ l=>jx _ (by omega))
  have y(r:Nat)(e:r≤k):iter D P r (Y j)=0:=iter_nul (fun _ l=>jy _ (by omega))
  have p:Drop D P F X Y s t i j k:=by
    refine ⟨a,?_,fun r l=>⟨ix r (by omega),x r (by omega)⟩⟩
    intro r l
    apply Pen.freeze _ (h.col i) (h.col j) (h.diff _ _ d.symm)
    · rw [ix _ (by omega),iy _ (by omega)];grind
    rw [x _ l,y _ l];grind
  obtain ⟨u,w⟩:=p.frozen k (Nat.le_refl _)
  refine ⟨iter D P k,cover (calm a h.stable _)
    (fun _ _=>struck (fun _ _=>(g _ (by omega)).2.2.1))
    (fun _ _=>struck (fun _ _=>(g _ (by omega)).2.2.2)),
    u,w,ix _ (by omega),x _ (by omega),(h.water (by omega) thin f p).1.1,?_⟩
  rw [shift u,shift w]
  have a₁:=(iter D P (k+1)).along (h.col i)
  have a₂:=(iter D P (k+1)).along (h.col j)
  rw [ix _ (by omega),iy _ (by omega)] at a₁
  rw [first jx,first jy,(g _ (by omega)).1,(g _ (by omega)).2.1] at a₂
  grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.freezeJets