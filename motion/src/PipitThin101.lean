import PipitTwin101
import PipitRatio101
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


theorem Board.down (h:Board D F X Y n s t) (v:k≤n) (wide:¬Low D F (X i) (Y i) (k+1)):
    ¬Low D F (X i) (Y i) k:=by
  obtain ⟨P,p,x,y,_⟩:=h.edgeJet wide
  let Q:=P.bracket D
  have x₀:∀r,r<k+1→P (power D (X i) r)=0:=fun _ a=>p (Gen.has _ (inX _ _ _ a))
  have y₀:∀r,r<k+1→P (power D (Y i) r)=0:=fun _ a=>p (Gen.has _ (inY _ _ _ a))
  have q:Q.quiet (Gen F (steps D (X i) (Y i) k)):=by
    apply cover (calm (p.nest (Gen.sub _ _)) h.stable 1)
    · intro m e
      change P (D _)-D (P _)=0
      rw [power_next,x₀ _ (by omega),x₀ _ (by omega),D.zero];grind
    intro m e
    change P (D _)-D (P _)=0
    rw [power_next,y₀ _ (by omega),y₀ _ (by omega),D.zero];grind
  have x':Q (power D (X i) k)=1:=by
    simp only [Q,Pen.bracket,power_next,x,x₀ _ (by omega:k<k+1),D.zero];grind
  have y':Q (power D (Y i) k)=s:=by
    simp only [Q,Pen.bracket,power_next,y,y₀ _ (by omega:k<k+1),D.zero];grind
  intro p₀
  have c:=h.low v p₀ q (by grind)
  grind

theorem Board.wide (h:Board D F X Y n s t) (v:k≤n) (a:¬Low D F (X i) (Y i) k)
    (w:m≤k):¬Low D F (X i) (Y i) m:=by
  induction k with
  | zero=>rw [show m=0 by omega];exact a
  | succ k ih=>
    by_cases p:m=k+1
    · rw [p];exact a
    exact ih (by omega) (h.down (by omega) a) (by omega)

theorem Board.first_pair (h:Board D F X Y n s t) (v:k≤n) (a:¬Low D F (X i) (Y i) k)
    (w:1≤k):Free (Gen F [X i,Y i]) [D (X i),D (Y i)]:=by
  have l:=h.wide v a w
  exact .cons (fun p=>l (.inr p)) (.cons (fun p=>l (.inl p)) .nil)

theorem Board.raised (h:Board D F X Y n s t) (v:k≤n) (a:¬Low D F (X i) (Y i) k)
    (w:m≤k):Rise D F (X i) (Y i) m:=fun e=>h.wide v a w (.inr e.1)

theorem Board.twin (h:Board D F X Y n s t) (v:k+1≤n) (kp:0<k)
    (d:i≠j) (e:i≠o) (f:j≠o)
    (wi:¬Low D F (X i) (Y i) k) (wj:¬Low D F (X j) (Y j) k)
    (thin:Low D F (X o) (Y o) k)
    (g:∀i j o:Role,i≠j→i≠o→j≠o→Sight F D s t (X i) (X j) (X o))
    (c:Dep F (cross X)):
    Arena F [s,t,D s,D t,X i] (X o):=by
  obtain ⟨a,r⟩:=h.rain v thin wi (fun _ a b=>g _ _ _ a e b)
  obtain ⟨b,r'⟩:=h.rain v thin wj (fun _ a b=>g _ _ _ a f b)
  obtain ⟨P,Q,z,q,q',w⟩:=r.wind r' h d e f (fun _ a b=>g _ _ _ e (Ne.symm a) (Ne.symm b)) (g _ _ _ f d.symm e.symm)
  have u:Gauge D F s t (X i) (Q (X i)) k:=by
    rw [q]
    exact r.gauge h v d f (g _ _ _ d e f) (g _ _ _ f d.symm e.symm)
  have m:Gauge D F s t (X j) (Q (X j)) k:=by
    rw [q']
    exact r'.gauge h v d.symm e (g _ _ _ d.symm f e) (g _ _ _ e d f.symm)
  obtain ⟨a,b,l⟩:=common h.diff (z.left.fix.dep h.ch h.base c) (z.right.fix.dep h.ch h.base c) w
  have y:=z.right.low
  have j₀:=l o
  exact z.clash kp h.ch (w i) u (h:=a) (by rw [l];grind) (h.diff _ _ e)
    (w j) m (by rw [l];grind) (h.diff _ _ f) (h.diff _ _ d)

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.twin