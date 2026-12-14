import PipitStop101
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


theorem locked_iter (D P:Pen K) (u:D z=0) (v:P z=0) (k:Nat):
    iter D P k z=0:=by
  induction k with
  | zero=>exact v
  | succ k ih=>rw [next];simp only [Pen.bracket,u,ih,D.zero,Pen.zero];grind

theorem Calm.holds (h:Calm D F X Y n s t) (d:i≠j) :
    Know (Gen F [s,t,X i,X j,D s,D t]) (cross X):=by
  apply h.toBoard.nonseven _ (h.small _ _)
  apply rank_transport h.base (h.six d) (by simp)
  intro i m;apply Gen.has;simp at m ⊢;grind

theorem Calm.flurry (h:Calm D F X Y n s t) (v:k+1≤n) (kp:0<k)
    (e:i≠o) (g:D (cross X)=0)
    (thin:Low D F (X o) (Y o) k) (wide:¬Low D F (X i) (Y i) k):
    ∃b:K,Rain D F X Y s t b k i o ∧ ∀j:Role,i≠j→j≠o→
      ∃P:Pen K,Pulse F D s t (X i) (X o) (X j) b P ∧ P (cross X)=0:=by
  obtain ⟨P,p,q,w,l⟩:=h.toBoard.edgeJet wide
  suffices m:∀j:Role,i≠j→j≠o→∃Q:Pen K,
      Pulse F D s t (X i) (X o) (X j) (normal D s (X i) (Y i) P (k+1)) Q ∧ Q (cross X)=0 by
    refine ⟨_,⟨?_,l⟩,m⟩
    intro j d f
    obtain ⟨Q,a,_⟩:=m _ d f
    exact ⟨Q,a⟩
  intro j d f
  obtain ⟨Q,z,r,u,m,n⟩:=h.toBoard.drip v d p q w
  obtain ⟨⟨c,_⟩,_⟩:=h.toBoard.water v thin (h.sees _ _ _ d e f) z
  obtain ⟨a,a'⟩:=z.frozen k (Nat.le_refl _)
  refine ⟨iter D Q k,⟨calm z.fix h.stable _,a,a',r,c,u,?_,?_⟩,locked_iter D Q g ?_ _⟩
  · rw [shift a,shift a',m]
  · rw [shift a,shift a',n]
  have b:=z.frozen 0 (by omega)
  have l:=z.frozen 1 kp
  have y:=z.star 0 kp
  have w₀:=shift b.1
  have w₁:=shift b.2
  simp only [iter] at b y w₀ w₁ l
  apply h.holds d Q
  exact z.fix.gen (by simp [b.1,b.2,y.1,y.2,w₀.trans l.1,w₁.trans l.2])

theorem Flow.free (p:Flow F D s t w u v P)
    (q:Pulse F D s t x w y a Q) (m:Pulse F D s t y w x b H)
    (q₀:Q z=0) (m₀:H z=0) (nz:a≠0) (nb:b≠0) (_d:x≠y)
    (r:P x=a⁻¹*(u*x+v)) (t':P y=b⁻¹*(u*y+v))
    (f:Know (Gen F [s,t,x,y,D s,D t]) z):
    P z=0:=by
  let M:Pen K:=(P.minus Q (P x)).minus H (P y)
  have qx:=q.norm
  have mx:=m.still
  have my:=m.norm
  have qy:=q.still
  have e:=p.speed.1
  have e':=p.speed.2
  have l:=Field.mul_inv_cancel nz
  have l':=Field.mul_inv_cancel nb
  have a₀:M (D s)*x+M (D t)=0:=by simp only [M,Pen.minus];grind
  have a₁:M (D s)*y+M (D t)=0:=by simp only [M,Pen.minus];grind
  have c:M (D s)=0:=by grind
  have c':M (D t)=0:=by grind
  have x₀:M x=0:=by simp only [M,Pen.minus,q.pivot,m.frozen];grind
  have y₀:M y=0:=by simp only [M,Pen.minus,m.pivot,q.frozen];grind
  have s₀:M s=0:=by simp only [M,Pen.minus,p.line.1,q.left,m.left];grind
  have t₀:M t=0:=by simp only [M,Pen.minus,p.line.2,q.right,m.right];grind
  have v:M.quiet F:=(p.fix.sub q.fix _).sub m.fix _
  have b:=f M (v.gen (by simp [c,c',x₀,y₀,s₀,t₀]))
  simp only [M,Pen.minus,q₀,m₀] at b;grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Calm.flurry