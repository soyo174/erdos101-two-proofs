import PipitSail101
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


theorem Wind.form (z:Wind F D s t w P Q) (p:P x=x*Q x)
    (c:Gauge D F s t x (Q x) k):
    P (Q x) - x*Q (Q x)=((k+1:Nat):K)*Q x*Q x:=by
  obtain ⟨l,⟨m,n⟩,_,⟨a,b⟩⟩:=z.left
  obtain ⟨l',⟨m',n'⟩,_,⟨a',b'⟩⟩:=z.right
  have q:Rail F D s t x (P.minus Q x):=
    ⟨l.sub l' _,by simp only [Pen.minus,m,m'];grind,by simp only [Pen.minus,n,n'];grind,
     by simp only [Pen.minus,p];grind,by simp only [Pen.minus,a,a',b,b'];grind⟩
  have y:=c.vary _ q
  simp only [Pen.minus,a,a'] at y;grind

theorem Wind.integrate (z:Wind F D s t w P Q) (p:P x=x*Q x)
    (c:Gauge D F s t x (Q x) k) (f:Q x=h*(x-w)) (a:x≠w):
    P h - x*Q h=((k+1:Nat):K)*h*h*(x-w):=by
  have j:=z.form p c
  have o:P w=0:=z.left.low
  have l:Q w=0:=z.right.low
  rw [f,P.mul,Q.mul,P.sub,Q.sub,o,l] at j
  grind

theorem Wind.scale (z:Wind F D s t w P Q)
    (p:P x=x*Q x) (c:Gauge D F s t x (Q x) k) (f:Q x=h*(x-w)) (a:x≠w)
    (p':P y=y*Q y) (c':Gauge D F s t y (Q y) k) (f':Q y=h*(y-w)) (a':y≠w)
    (d:x≠y):
    P.bracket Q h=0:=by
  have j:=z.integrate p c f a
  have j':=z.integrate p' c' f' a'
  have l:Q h=0-((k+1:Nat):K)*h*h:=by grind
  have r:P h=w*(0-((k+1:Nat):K)*h*h):=by grind
  simp only [Pen.bracket]
  rw [r,l,P.sub,P.zero,P.mul,P.mul,stationary,Q.mul,z.right.low,Q.sub,Q.zero,Q.mul,Q.mul,stationary]
  grind

theorem Wind.gust (z:Wind F D s t w P Q) (kp:0<k) (ch:Unramified K)
    (p:P x=x*Q x) (c:Gauge D F s t x (Q x) k):
    P.bracket Q x≠0:=by
  have j:=z.form p c
  have g:=c.nz
  have v:=ch k kp
  rw [Semiring.natCast_succ] at j
  simp only [Pen.bracket]
  rw [p,Q.mul]
  grind

theorem Wind.clash (z:Wind F D s t w P Q) (kp:0<k) (ch:Unramified K)
    (p:P x=x*Q x) (c:Gauge D F s t x (Q x) k) (f:Q x=h*(x-w)) (a:x≠w)
    (p':P y=y*Q y) (c':Gauge D F s t y (Q y) k) (f':Q y=h*(y-w)) (a':y≠w)
    (d:x≠y):
    Arena F [s,t,D s,D t,x] w:=by
  have u:=z.scale p c f a p' c' f' a' d
  have n:=z.gust kp ch p c
  let C:=P.bracket Q
  have v:C w=0:=by simp only [C,Pen.bracket,z.left.low,z.right.low,P.zero,Q.zero];grind
  let S:=Arena F [s,t,D s,D t,x]
  have b:Base S:=Arena.base _ _
  have m:S x:=Arena.has _ (by simp)
  have r:S (Q x):=c.member
  have pa:P.stable S:=by
    apply Pen.carry
    · intro i e;rw [z.left.fix e];exact b.zero
    have q:S (P x):=by rw [p];exact b.mul m r
    intro i e;simp at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    · rw [z.left.line.1];exact b.zero
    · rw [z.left.line.2];exact b.zero
    · rw [z.left.speed.1];exact b.one
    · rw [z.left.speed.2];exact b.zero
    exact q
  have qa:Q.stable S:=by
    apply Pen.carry
    · intro i e;rw [z.right.fix e];exact b.zero
    intro i e;simp at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    · rw [z.right.line.1];exact b.zero
    · rw [z.right.line.2];exact b.zero
    · rw [z.right.speed.1];exact b.zero
    · rw [z.right.speed.2];exact b.one
    exact r
  have d:C.stable S:=fun _ v=>b.sub (pa (qa v)) (qa (pa v))
  have g:S h:=by
    have g₀:C (Q x)=h*C x:=by rw [f,C.mul,C.sub,v];change C h=0 at u;grind
    have g':h=C (Q x)*(C x)⁻¹:=by rw [g₀,Semiring.mul_assoc,Field.mul_inv_cancel n,Semiring.mul_one]
    rw [g'];exact b.mul (d r) (b.inv (d m) n)
  have e:=c.nz
  have h₀:h≠0:=by grind
  have g':w=x-Q x*h⁻¹:=by
    rw [f,show h*(x-w)*h⁻¹=x-w by rw [CommSemiring.mul_comm h,Semiring.mul_assoc,Field.mul_inv_cancel h₀];grind]
    grind
  rw [g'];exact b.sub m (b.mul r (b.inv g h₀))

end
end Array101.Pipit
#print axioms Array101.Pipit.Wind.clash