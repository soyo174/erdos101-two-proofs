import PipitChill101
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


theorem Calm.frost (h:Calm D F X Y n s t) (v:k+1≤n) (kp:0<k)
    (d:i≠j) (e:i≠o) (f:j≠o)
    (wi:¬Low D F (X i) (Y i) k) (wj:¬Low D F (X j) (Y j) k)
    (thin:Low D F (X o) (Y o) k)
    (c:D (cross X)=0):Arena F [s,t,D s,D t,X i] (X o):=by
  obtain ⟨a,r,y⟩:=h.flurry v kp e c thin wi
  obtain ⟨b,r',y'⟩:=h.flurry v kp f c thin wj
  have g:=h.sees
  obtain ⟨L,jl,j₀⟩:=y j d f
  obtain ⟨M,jm,j₁⟩:=y' i d.symm e
  obtain ⟨P,Q,z,q,q',w⟩:=r.wind r' h.toBoard d e f (fun _ a b=>g _ _ _ e (Ne.symm a) (Ne.symm b)) (g _ _ _ f d.symm e.symm)
  have u:Gauge D F s t (X i) (Q (X i)) k:=by
    rw [q]
    exact r.gauge h.toBoard v d f (g _ _ _ d e f) (g _ _ _ f d.symm e.symm)
  have m:Gauge D F s t (X j) (Q (X j)) k:=by
    rw [q']
    exact r'.gauge h.toBoard v d.symm e (g _ _ _ d.symm f e) (g _ _ _ e d f.symm)
  have lin (α β:K) (W:Pen K) (l:Flow F D s t (X o) α β W)
      (x:W (X i)=a⁻¹*(α*X i+β)) (y:W (X j)=b⁻¹*(α*X j+β)):
      W (cross X)=0:=
    l.free jl jm j₀ j₁ (jl.proper (g _ _ _ f d.symm e.symm) (h.diff _ _ d))
      (jm.proper (g _ _ _ e d f.symm) (h.diff _ _ d.symm)) (h.diff _ _ d) x y (h.holds d)
  have zp:=lin _ _ _ z.left (by rw [w i];grind) (by rw [w j];grind)
  have zq:=lin _ _ _ z.right (by grind) (by grind)
  obtain ⟨a,b,l⟩:=common h.diff zp zq w
  have y:=z.right.low
  have j₀:=l o
  exact z.clash kp h.ch (w i) u (h:=a) (by rw [l];grind) (h.diff _ _ e)
    (w j) m (by rw [l];grind) (h.diff _ _ f) (h.diff _ _ d)

theorem Calm.align (h:Calm D F X Y n s t) (v:2*(k+1)≤n) (kp:0<k)
    (i o:Role):Low D F (X i) (Y i) k↔Low D F (X o) (Y o) k:=by
  suffices g:∀i o:Role,Low D F (X o) (Y o) k→Low D F (X i) (Y i) k from
     ⟨g o i,g i o⟩
  intro i o r
  apply Classical.byContradiction
  intro w
  have e:i≠o:=by intro a;subst i;exact w r
  obtain ⟨j,d,f⟩:=spare i o
  by_cases b:Low D F (X j) (Y j) k
  · exact h.small i j o (h.toBoard.pulse_seven (by omega:2*k+1≤n) (by omega) d e f.symm
      (h.start _) (h.start _) (h.start _) w b r (h.five _ _ _ d e f.symm))
  have z:D (cross X)=0:=by
    apply Classical.byContradiction
    intro g
    exact h.small o i j (seven h.ch h.base h.relay h.col h.diff g h.pos h.stable
      v e.symm f d r (h.five _ _ _ e.symm f d))
  have a:=h.frost (by omega:k+1≤n) kp d e f.symm w b r z
  exact remove_last (l:=[s,t,D s,D t,X i]) h.base (h.six e) (a.dep h.ch (Gen.base _ _))

end
end Array101.Pipit
#print axioms Array101.Pipit.Calm.align