import ApertureBind101
import LatticeLaw101
/- Three polynomial vectors with one common denominator and an independent set of segment parameters. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian
open Sundial (Coeff)
open Array101.Lattice (Line fraction)
variable {p q r₁ r₂ a₁ b₁ c₁ f g : K×K→K} {H:Generic K}
  {P:List (K×K)} {u₁ v₁ x₁ y₁ x₂ y₂ x₃ y₃ A B C D:K}

structure Hit (S:K→Prop) (p q r:K×K→K) (x y:K) (P:Jet K):Prop where
  px:Coeff S p
  py:Coeff S q
  den:Coeff S r
  nz:r (x,y)≠0
  x0:p (x,y)=P.dx*r (x,y)
  y0:q (x,y)=P.dy*r (x,y)

variable {J:Jet K}

theorem Hit.widen (h:Hit S p q r₁ x y J) (m:Coeff S f) (u:f (x,y)≠0):
    Hit S (fun i=>p i*f i) (fun i=>q i*f i) (fun i=>r₁ i*f i) x y J:=
  ⟨h.px.mul m,h.py.mul m,h.den.mul m,by have:=h.nz;grind,
   by rw [h.x0,Semiring.mul_assoc],by rw [h.y0,Semiring.mul_assoc]⟩

theorem Hit.swap (h:Hit S p q r₁ x y J) (e:∀i:K×K,r₁ i=r₂ i):Hit S p q r₂ x y J:=
  funext e ▸ h

theorem Hit.values (h:Hit S p q r₁ x y J):
    fraction p r₁ x y=J.dx ∧ fraction q r₁ x y=J.dy:=by
  unfold fraction
  rw [h.x0,h.y0,Semiring.mul_assoc,Semiring.mul_assoc,Field.mul_inv_cancel h.nz,Semiring.mul_one,Semiring.mul_one]
  exact ⟨rfl,rfl⟩

theorem Generic.member (h:Generic K) (i:Role) (a:i≠.D): Free h.T [h.x i,h.y i]:=by
  obtain ⟨j,v,w,_⟩:=Sundial.fourth i .D i
  exact (h.independent i j a (Ne.symm w) v).1

theorem Generic.represent (h:Generic K) (i:Role) (a:i≠.D):
    ∃p q r,Hit h.T p q r (h.x i) (h.y i) (h.P i):=by
  obtain ⟨p,m,u,v,w,q⟩:=as_fraction h.base (h.exact_move i a).1
  obtain ⟨t,l,r,s,b,c⟩:=as_fraction h.base (h.exact_move i a).2
  exact ⟨_,_,_,u.mul s,r.mul v,v.mul s,by grind,by rw [q,Semiring.mul_assoc],by rw [c];grind⟩

structure Pattern (h:Generic K) (r:K×K→K) (p q:Role→K×K→K):Prop where
  grid:∀i,i≠.D→Hit h.T (p i) (q i) r (h.x i) (h.y i) (h.P i)

theorem Generic.model (h:Generic K):∃r p q,Pattern h r p q:=by
  have a:=h.member .A (by intro e;cases e)
  have b:=h.member .B (by intro e;cases e)
  have c:=h.member .C (by intro e;cases e)
  obtain ⟨p,q,r,u⟩:=h.represent .A (by intro e;cases e)
  obtain ⟨p',q',r',v⟩:=h.represent .B (by intro e;cases e)
  obtain ⟨p'',q'',r'',w⟩:=h.represent .C (by intro e;cases e)
  let mix (p q s:K×K→K):Role→K×K→K
    | .A => fun i=>p i*(r' i*r'' i)
    | .B => fun i=>q i*(r i*r'' i)
    | _ => fun i=>s i*(r i*r' i)
  refine ⟨fun i=>r i*(r' i*r'' i),mix p p' p'',mix q q' q'',?_⟩
  constructor
  intro i m
  cases i with
  | D=>exact (m rfl).elim
  | A=>
    have e:=Motion.across h.base a v.den v.nz
    have f:=Motion.across h.base a w.den w.nz
    exact u.widen (v.den.mul w.den) (by grind)
  | B=>
    have e:=Motion.across h.base b u.den u.nz
    have f:=Motion.across h.base b w.den w.nz
    exact (v.widen (u.den.mul w.den) (by grind)).swap (fun _=>by grind)
  | C=>
    have e:=Motion.across h.base c u.den u.nz
    have f:=Motion.across h.base c v.den v.nz
    exact (w.widen (u.den.mul v.den) (by grind)).swap (fun _=>by grind)

theorem Generic.parameters (h:Generic K) :
    ∃x y a b d,Free h.T [x,y,a,b,d] ∧
      h.x .A=x ∧ h.y .A=y ∧ h.x .B=x+a ∧ h.y .B=y+b ∧
      h.x .C=x+d*a ∧ h.y .C=y+d*b ∧ b=h.s*a:=by
  let x:=h.x .A
  let y:=h.y .A
  let a:=h.x .B-x
  let b:=h.s*a
  let d:=(h.x .C-x)*a⁻¹
  have n:a≠0:=by
    intro u
    have e:h.x .B=h.x .A:=by unfold a x at u;grind
    have m:=rank_shortens h.base h.gen (r:=[h.t,h.s,h.x .A,h.x .C])
      (fun _ p=>Gen.has _ (by simp [e] at p ⊢;grind))
    simp at m
  have e:h.x .B=x+a:=by unfold a;grind
  have j:h.x .C=x+d*a:=by unfold d;rw [Semiring.mul_assoc,Field.inv_mul_cancel n];grind
  have v:y=h.s*x+h.t:=h.pos _
  have g:h.y .B=y+b:=by rw [h.pos,e,v];unfold b;grind
  have l:h.y .C=y+d*b:=by rw [h.pos,j,v];unfold b;grind
  refine ⟨x,y,a,b,d,?_,rfl,rfl,e,g,j,l,rfl⟩
  let L:=[x,y,a,b,d]
  have z:=Gen.base h.T L
  have A:Gen h.T L x:=Gen.has _ (by simp [L])
  have B:Gen h.T L y:=Gen.has _ (by simp [L])
  have C:Gen h.T L a:=Gen.has _ (by simp [L])
  have D:Gen h.T L b:=Gen.has _ (by simp [L])
  have E:Gen h.T L d:=Gen.has _ (by simp [L])
  have m:=z.mul D (z.inv C n)
  rw [show b*a⁻¹=h.s by unfold b;rw [Semiring.mul_assoc,Field.mul_inv_cancel n,Semiring.mul_one]] at m
  have q:=z.sub B (z.mul m A)
  rw [show y-h.s*x=h.t by rw [v];grind] at q
  apply rank_transport (r:=L) h.base h.gen (Nat.le_refl 5)
  intro t u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl
  · exact q
  · exact m
  · exact A
  · rw [e];exact z.add A C
  rw [j];exact z.add A (z.mul E C)

theorem Hit.stays (u:Hit S p q r₁ x y J)
    (e:Braid S P x z) (h:Braid S P y w) (a:r₁ (z,w)≠0):
    Stay S P J.dx (fraction p r₁ z w) ∧ Stay S P J.dy (fraction q r₁ z w):=by
  have v:=Braid.through u.den e h
  constructor
  · refine ⟨_,_,v,u.nz,a,?_⟩
    rw [←u.x0,fraction,Semiring.mul_assoc,Field.inv_mul_cancel a,Semiring.mul_one]
    exact Braid.through u.px e h
  refine ⟨_,_,v,u.nz,a,?_⟩
  rw [←u.y0,fraction,Semiring.mul_assoc,Field.inv_mul_cancel a,Semiring.mul_one]
  exact Braid.through u.py e h

end
end Aperture101.Motion
