import ApertureArchway101
/- Classifying the infinitesimal projective equations by the two commuting formal partials in characteristic zero. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

variable {P Q:Diff T} {f:K→K} {i₁ j₁ p₁ p₂ q₁ q₂ x₁ y₁ z₁:K}

open Array101.Pearl (xfield yfield)

structure Immune (P Q:Diff T) (v:K):Prop where
  mem:T v
  fp:P.fn v=0
  fq:Q.fn v=0

theorem Immune.algebraic (z:Immune P Q v) (r:Duo S T x y P Q):Dep S v:=
  r.constant z.mem z.fp z.fq

theorem Duo.summits (r:Duo S T x y P Q) (p:T u) (q:T v) (e:Straight P Q u v):
    Immune P Q (P.fn (Q.fn v)) ∧ Immune P Q (P.fn (Q.fn u)):=by
  have k₁:P.fn (P.fn (Q.fn v))=0:=by
    rw [r.commute q,r.commute (P.val q),e.vxx,Q.zero r.field]
  have k₂:Q.fn (P.fn (Q.fn u))=0:=by
    rw [←r.commute (Q.val p),e.uyy,P.zero r.field]
  have j:=P.val (Q.val p)
  have l:=P.val (Q.val q)
  have a:Q.fn (P.fn (Q.fn v))=P.fn (P.fn (Q.fn u))+P.fn (P.fn (Q.fn u)):=by
    rw [←r.commute (Q.val q),e.vyy,P.add r.field j j]
  have b:P.fn (P.fn (Q.fn u))=Q.fn (P.fn (Q.fn v))+Q.fn (P.fn (Q.fn v)):=by
    rw [r.commute p,r.commute (P.val p),e.uxx,Q.add r.field l l]
  have n:=r.ch 3 (by decide)
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at n
  have v₀:(1+1+1:K)≠0:=by grind
  exact ⟨⟨l,k₁,by grind⟩,⟨j,by grind,k₂⟩⟩

theorem Duo.first_stage (r:Duo S T x y P Q) (p:T u) (q:T v) (e:Straight P Q u v)
    (f:Immune P Q i) (g:Immune P Q j) (a:i=P.fn (Q.fn v)) (b:j=P.fn (Q.fn u)):
    Immune P Q (P.fn u-((i*x+j*y)+i*x)) ∧ Immune P Q (Q.fn u-j*x) ∧
    Immune P Q (P.fn v-i*y) ∧ Immune P Q (Q.fn v-((i*x+j*y)+j*y)):=by
  have lx:=r.field.mul f.mem r.left
  have ly:=r.field.mul g.mem r.right
  have tx:=r.field.mul g.mem r.left
  have ty:=r.field.mul f.mem r.right
  have lh:=r.field.add lx ly
  have A:P.fn (i*x)=i:=by rw [P.mul f.mem r.left,f.fp,r.px];grind
  have B:Q.fn (i*x)=0:=by rw [Q.mul f.mem r.left,f.fq,r.qx];grind
  have C:P.fn (j*y)=0:=by rw [P.mul g.mem r.right,g.fp,r.py];grind
  have D:Q.fn (j*y)=j:=by rw [Q.mul g.mem r.right,g.fq,r.qy];grind
  have E:P.fn (j*x)=j:=by rw [P.mul g.mem r.left,g.fp,r.px];grind
  have F:Q.fn (j*x)=0:=by rw [Q.mul g.mem r.left,g.fq,r.qx];grind
  have G:P.fn (i*y)=0:=by rw [P.mul f.mem r.right,f.fp,r.py];grind
  have H:Q.fn (i*y)=i:=by rw [Q.mul f.mem r.right,f.fq,r.qy];grind
  have m:=r.field.add lh lx
  have n:=r.field.add lh ly
  refine ⟨⟨r.field.sub (P.val p) m,?_,?_⟩,⟨r.field.sub (Q.val p) tx,?_,?_⟩,
      ⟨r.field.sub (P.val q) ty,?_,?_⟩,⟨r.field.sub (Q.val q) n,?_,?_⟩⟩
  · rw [P.sub (P.val p) m,P.add r.field lh lx,P.add r.field lx ly,A,C,e.uxx];grind
  · rw [Q.sub (P.val p) m,Q.add r.field lh lx,Q.add r.field lx ly,B,D,←r.commute p];grind
  · rw [P.sub (Q.val p) tx,E];grind
  · rw [Q.sub (Q.val p) tx,F,e.uyy];grind
  · rw [P.sub (P.val q) ty,G,e.vxx];grind
  · rw [Q.sub (P.val q) ty,H,←r.commute q];grind
  · rw [P.sub (Q.val q) n,P.add r.field lh ly,P.add r.field lx ly,A,C];grind
  · rw [Q.sub (Q.val q) n,Q.add r.field lh ly,Q.add r.field lx ly,B,D,e.vyy];grind

theorem Duo.last_stage (r:Duo S T x y P Q) (p:T u) (q:T v)
    (f:Immune P Q i) (g:Immune P Q j)
    (c₁:Immune P Q a) (c₂:Immune P Q b) (c₃:Immune P Q c) (c₄:Immune P Q d)
    (t₁:a=P.fn u-((i*x+j*y)+i*x)) (t₂:b=Q.fn u-j*x)
    (t₃:c=P.fn v-i*y) (t₄:d=Q.fn v-((i*x+j*y)+j*y)):
    Immune P Q (u-(a*x+b*y+(i*x+j*y)*x)) ∧ Immune P Q (v-(c*x+d*y+(i*x+j*y)*y)):=by
  have A:=r.field.mul c₁.mem r.left
  have B:=r.field.mul c₂.mem r.right
  have C:=r.field.mul c₃.mem r.left
  have D:=r.field.mul c₄.mem r.right
  have E:=r.field.mul f.mem r.left
  have F:=r.field.mul g.mem r.right
  have G:=r.field.add E F
  have H:=r.field.mul G r.left
  have I:=r.field.mul G r.right
  have px:P.fn (i*x+j*y)=i:=by
    rw [P.add r.field E F,P.mul f.mem r.left,P.mul g.mem r.right,f.fp,g.fp,r.px,r.py];grind
  have qx:Q.fn (i*x+j*y)=j:=by
    rw [Q.add r.field E F,Q.mul f.mem r.left,Q.mul g.mem r.right,f.fq,g.fq,r.qx,r.qy];grind
  have m:=r.field.add (r.field.add A B) H
  have n:=r.field.add (r.field.add C D) I
  refine ⟨⟨r.field.sub p m,?_,?_⟩,⟨r.field.sub q n,?_,?_⟩⟩
  · rw [P.sub p m,P.add r.field (r.field.add A B) H,P.add r.field A B,
      P.mul c₁.mem r.left,P.mul c₂.mem r.right,P.mul G r.left,c₁.fp,c₂.fp,r.px,r.py,px];grind
  · rw [Q.sub p m,Q.add r.field (r.field.add A B) H,Q.add r.field A B,
      Q.mul c₁.mem r.left,Q.mul c₂.mem r.right,Q.mul G r.left,c₁.fq,c₂.fq,r.qx,r.qy,qx];grind
  · rw [P.sub q n,P.add r.field (r.field.add C D) I,P.add r.field C D,
      P.mul c₃.mem r.left,P.mul c₄.mem r.right,P.mul G r.right,c₃.fp,c₄.fp,r.px,r.py,px];grind
  · rw [Q.sub q n,Q.add r.field (r.field.add C D) I,Q.add r.field C D,
      Q.mul c₃.mem r.left,Q.mul c₄.mem r.right,Q.mul G r.right,c₃.fq,c₄.fq,r.qx,r.qy,qx];grind

structure GaugeData (P Q:Diff T) (x y u v:K) (p q a b c d i j:K):Prop where
  pu:Immune P Q p
  pv:Immune P Q q
  ca:Immune P Q a
  cb:Immune P Q b
  cc:Immune P Q c
  cd:Immune P Q d
  ci:Immune P Q i
  cj:Immune P Q j
  L:u=xfield p a b i j x y
  M:v=yfield q c d i j x y
  A:P.fn u=a+(i*x+j*y)+i*x
  B:Q.fn u=b+j*x
  C:P.fn v=c+i*y
  D:Q.fn v=d+(i*x+j*y)+j*y

theorem Duo.integrate (r:Duo S T x y P Q) (p:T u) (q:T v) (e:Straight P Q u v):
    ∃p q a b c d i j:K,GaugeData P Q x y u v p q a b c d i j:=by
  obtain ⟨f,g⟩:=r.summits p q e
  obtain ⟨a,b,c,d⟩:=r.first_stage p q e f g rfl rfl
  obtain ⟨z,w⟩:=r.last_stage p q f g a b c d rfl rfl rfl rfl
  refine ⟨_,_,_,_,_,_,_,_,z,w,a,b,c,d,f,g,?_,?_,?_,?_,?_,?_⟩
  · unfold xfield;grind
  · unfold yfield;grind
  all_goals grind

theorem GaugeData.normal (h:GaugeData P Q x (a*x+b) u v p₁ p₂ i₁ j₁ q₁ q₂ i j)
    (r:K) (l:v-a*u=c*x+d)
    (m:c=P.fn v+a*Q.fn v-a*(P.fn u+a*Q.fn u)):
    yfield p₂ q₁ q₂ i j r (a*r+b)-a*xfield p₁ i₁ j₁ i j r (a*r+b)=c*r+d:=by
  rw [h.A,h.B,h.C,h.D] at m
  rw [h.L,h.M] at l
  unfold xfield yfield at *
  grind

end
end Aperture101.Motion
