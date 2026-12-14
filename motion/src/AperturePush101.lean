import AperturePortal101
import FluxCenter101
/- Differentiate the projected second-column coefficients after identification of two free coordinate planes. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Meridian hiding keys
open Array101.Spur (mon dot row keys pair_left dual node block)
open Array101.Flux (Test Step Slab)
variable {P Q:Jet K} {φ ψ:K→K}

open Sundial (Coeff)
variable {f g:K×K→K} {θ:K→K} {H:Trace.Map S} {t:K}

theorem cloud_two (ch:Unramified K) : (2:K)≠0:=by
  have a:=ch 2 (by decide)
  rwa [←Semiring.ofNat_eq_natCast] at a

theorem splitter (s:Base S) (m:¬S j) :∃F:Trace.Map S,(∀r,S (F.get r)) ∧ F.get 1=0 ∧ F.get j=1:=by
  obtain ⟨G,g,o⟩:=Trace.project s (c:=1) (Ne.symm Field.zero_ne_one)
  have nz:j-G.get j*1≠0:=by intro e;exact m (show j=G.get j by grind ▸ g j)
  obtain ⟨F,f,b⟩:=Trace.project s nz
  refine ⟨G.clear 1 F,fun r=>?_,?_,?_⟩
  · rw [G.clear_get g];exact f _
  · rw [G.clear_get g,o,show (1:K)-1*1=0 by grind,F.zero]
  rw [G.clear_get g];exact b

theorem map_scalar (F:Trace.Map S) (o:F.get 1=1) (a:S i) : F.get i=i:=by
  have p:=F.mul a 1;rw [Semiring.mul_one,o,Semiring.mul_one] at p;exact p

theorem tilted (F:Trace.Map S) (h:∀r,S (F.get r)) (a:K) :
    ∀r,S ((F.pull a).get r):=fun _=>h _

theorem induce (c:Rebase S z w x y θ) (F:Trace.Map (Gen S [z,w])) (h:∀r,Gen S [z,w] (F.get r))
    (p:S t) (q:S u):
    ∃b:K→K, Component S b ∧ Step z w x y t u (fun j=>θ (F.get j)) b:=by
  obtain ⟨D,m,r,l⟩:=pair_diff c.base c.hi p q
  let a j:=θ (F.get j)
  let b j:=D.fn (a j)
  have ia (j:K) : Gen S [x,y] (a j):=c.out (h _)
  have sub (v e:K):a (v-e)=a v-a e:=by unfold a;rw [F.sub,c.sub (h _) (h _)]
  have mul {v:K} (s:Gen S [z,w] v) (e:K):a (v*e)=θ v*a e:=by
    unfold a;rw [F.mul s,c.mul s (h _)]
  have sb (v e:K):b (v-e)=b v-b e:=by unfold b;rw [sub,D.sub (ia _) (ia _)]
  have mb {v:K} (s:Gen S [z,w] v) (e:K):
      b (v*e)=θ v*b e+D.fn (θ v)*a e:=by
    unfold b;rw [mul s,D.mul (c.out s) (ia _)];grind
  have Z:Gen S [z,w] z:=Gen.has _ (by simp)
  have W:Gen S [z,w] w:=Gen.has _ (by simp)
  refine ⟨b,⟨sb,fun v e u=>?_⟩,sub,sb,?_,?_,?_,?_⟩
  · rw [mb (Gen.sub _ _ u),c.stable u,m _ u];grind
  · intro e;exact (mul Z e).trans (by rw [c.fx])
  · intro e;exact (mul W e).trans (by rw [c.fy])
  · intro e;rw [mb Z,c.fx,r]
  intro e;rw [mb W,c.fy,l]

def slope (P:Jet K):=P.dx⁻¹*P.dy

theorem slope_ok (h:P.dx≠0):P.dy=P.dx*slope P:=by
  rw [slope,←Semiring.mul_assoc,Field.mul_inv_cancel h,Semiring.one_mul]

def Claim (S:K→Prop) (θ:K→K) (i j:K):=
  ∀F:Trace.Map S,(∀r,S (F.get r))→
    θ (F.get (j*j))-2*i*θ (F.get j)+i*i*θ (F.get 1)=0

theorem square_test (ch:Unramified K) (c:Rebase S z w x y θ)
    (r:Transfer S x y P z w Q) (h:P.dx≠0) (l:Q.dx≠0):
    Claim (Gen S [z,w]) θ (slope P) (slope Q):=by
  intro F f
  let t:=Q.dx⁻¹*Q.dx⁻¹
  let H:=F.pull t
  have v:=tilted F f t
  obtain ⟨b,p,s⟩:=induce c H v c.base.one c.base.zero
  obtain ⟨d,q,u⟩:=induce c H v c.base.zero c.base.one
  have e:=Array101.Flux.square s u (r _ p) (r _ q) (cloud_two ch)
  have nl:=Field.inv_mul_cancel l
  simp only [H,Trace.Map.pull] at e
  rw [show t*(Q.dy*Q.dy)=slope Q*slope Q by unfold t slope;grind,
    show t*(Q.dx*Q.dy)=slope Q by unfold t slope;grind,
    show t*(Q.dx*Q.dx)=1 by unfold t;grind,slope_ok h] at e
  grind

theorem deduced (ch:Unramified K) (c:Rebase S z w x y θ) (h:Claim (Gen S [z,w]) θ i j):
    Gen S [x,y] i ∧ (Gen S [z,w] j → θ j=i):=by
  have n:=cloud_two ch
  have s:=Gen.base S [z,w]
  by_cases t:Gen S [z,w] j
  · obtain ⟨F,f,o⟩:=Trace.project s (c:=1) (Ne.symm Field.zero_ne_one)
    have p:=h F f
    rw [o,c.stable c.base.one,map_scalar F o t,map_scalar F o (s.mul t t),c.mul t t] at p
    have e:θ j=i:=by grind
    exact ⟨e ▸ c.out t,fun _=>e⟩
  obtain ⟨F,f,o,l⟩:=splitter s t
  have p:=h F f
  rw [l,o,c.stable c.base.one,c.stable c.base.zero] at p
  have a:θ (F.get (j*j))=2*i:=by grind
  have k:=c.out (f (j*j))
  rw [a] at k
  have b:=Gen.base S [x,y]
  have v:=b.mul (b.inv (Array101.Flux.twob b) n) k
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel n,Semiring.one_mul] at v
  exact ⟨v,fun u=>(t u).elim⟩

theorem rational_slopes (ch:Unramified K) (s:Base S) (a:Free S [x,y]) (b:Free S [z,w])
    (r:Transfer S x y P z w Q) (t:Transfer S z w Q x y P)
    (h:P.dx≠0) (l:Q.dx≠0):
    Carries S x y z w (slope P) (slope Q):=by
  obtain ⟨θ,c⟩:=rebase s b a
  obtain ⟨ψ,g⟩:=rebase s a b
  have p:=deduced ch c (square_test ch c r h l)
  have q:=deduced ch g (square_test ch g t l h)
  exact (q.2 p.1) ▸ g.val p.1

theorem Generic.rays (h:Generic K) (i j:Role) (a:i≠.D) (b:j≠.D):
    Carries h.T (h.x i) (h.y i) (h.x j) (h.y j) (slope (h.P i)) (slope (h.P j)):=by
  have r (i j:Role) (a:i≠.D) (b:j≠.D) (n:i≠j):=
    rational_slopes h.char h.base (h.independent i j a b n).1
      (h.independent j i b a (Ne.symm n)).1 (h.across i j a b n)
      (h.across j i b a (Ne.symm n)) (h.nz i a) (h.nz j b)
  by_cases e:i=j
  · subst j
    obtain ⟨k,u,v,_⟩:=Sundial.fourth i .D i
    obtain ⟨f,g,m,n,o,t,_⟩:=r i k a (Ne.symm v) u
    exact ⟨_,_,m,n,o,t,o,t⟩
  exact r i j a b e

end
end Aperture101.Motion
