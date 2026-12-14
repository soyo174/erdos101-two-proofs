import LatticeStrip101
import LatticeFit101
namespace Array101.Lattice
open Lean.Grind Aperture101.Motion
open Aperture101 Aperture101.Trace Aperture101.Drift Aperture101.Sundial
open Array101.Pearl
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Ring.intCast Semiring.natCast
variable {K:Type} [Field K] {S:K→Prop} {x y z w i j t u v a b c d f g:K}
  {p q r:K×K→K} {X Y:K→K→K} {n m k:Nat}

theorem table (s:Base S) (sx:S x) (sy:S y) (m:Coeff S p) (n:Coeff S r)
    (q:Strip r x y):QuadValues S (fraction p r) x y:=by
  have c (u v:K) (i:S u) (j:S v) (a:r (u,v)≠0): S (fraction p r u v):=
    s.mul (Flux.on_base m s i j) (s.inv (Flux.on_base n s i j) a)
  have a:=q 0
  have b:=q.step 0
  simp only [Semiring.natCast_zero,Semiring.add_zero] at a b
  have h:=s.add sx (Flux.twob s)
  have z:=s.add sy (Flux.twob s)
  exact ⟨c _ _ sx sy a.1,c _ _ h sy b.1,c _ _ sx z a.2.2.1,c _ _ h z b.2.2.1⟩

theorem snap (q:Strip r x y) {U V:K→K→K} (p:Fits X U x y) (f:Fits Y V x y):
    Square r (fun x y=>X x y-U x y) (fun x y=>Y x y-V x y) x y:=by
  have a:=q 0
  have b:=q.step 0
  simp only [Semiring.natCast_zero,Semiring.add_zero] at a b
  unfold Fits at p f
  exact ⟨⟨a.1,by grind,by grind⟩,⟨b.1,by grind,by grind⟩,
    ⟨a.2.2.1,by grind,by grind⟩,⟨b.2.2.1,by grind,by grind⟩⟩

theorem extend (h:Unramified K) (s:Base S) (sx:S x) (sy:S y) (m:Coeff S p)
    (n:Coeff S r) (a:Coeff S (fun z=>X z.1 z.2))
    (e:∀i j:Nat,r (x+2*((i:K)+j+1),y+2*j)≠0→
      fraction p r (x+2*((i:K)+j+1)) (y+2*j)-X (x+2*((i:K)+j+1)) (y+2*j)=0):
    ∀u v:K,r (u,v)≠0→fraction p r u v=X u v:=by
  have b:=extrapolate h s (n.mul (m.sub (a.mul n))) sx sy
  have t (u v:K) (eq:r (u,v)≠0→fraction p r u v-X u v=0):
      r (u,v)*(p (u,v)-X u v*r (u,v))=0:=by
    by_cases d:r (u,v)=0
    · rw [d];grind
    have c:=eq d
    unfold fraction at c
    have:=Field.mul_inv_cancel d
    grind
  intro u v g
  have w:r (u,v)*(p (u,v)-X u v*r (u,v))=0:=b (fun i j=>t _ _ (e i j)) u v
  have k:=cancel g w
  have:=Field.mul_inv_cancel g
  unfold fraction
  grind

theorem classify (ch:Unramified K) (s:Base S) (cp:Coeff S p) (cq:Coeff S q) (cr:Coeff S r)
    (good:∃x y,r (x,y)≠0) (line:Line r (fraction p r) (fraction q r)):
    ∃u v a b c d f g:K,S u∧S v∧S a∧S b∧S c∧S d∧S f∧S g∧∀x y,r (x,y)≠0→
      fraction p r x y=xfield u a b f g x y ∧ fraction q r x y=yfield v c d f g x y:=by
  obtain ⟨x,y,sx,sy,m⟩:=strip ch s cr good
  obtain ⟨u,v,a,b,c,d,f,g,su,sv,sa,sb,sc,sd,sf,sg,p₀,q₀⟩:=
    interpolate ch s sx sy (table s sx sy cp cr m) (table s sx sy cq cr m)
  have g₀:=line.sub (project r u v a b c d f g)
  have w:=lattice ch g₀ (snap m p₀ q₀) m
  have h:Coeff S (fun z:K×K=>f*z.1+g*z.2):=
    Flux.plus s (.mul (.lit sf) .fst) (.mul (.lit sg) .snd)
  have l:Coeff S (fun z:K×K=>xfield u a b f g z.1 z.2):=
    Flux.plus s (Flux.plus s (Flux.plus s (.lit su) (.mul (.lit sa) .fst))
      (.mul (.lit sb) .snd)) (.mul h .fst)
  have o:Coeff S (fun z:K×K=>yfield v c d f g z.1 z.2):=
    Flux.plus s (Flux.plus s (Flux.plus s (.lit sv) (.mul (.lit sc) .fst))
      (.mul (.lit sd) .snd)) (.mul h .snd)
  have p₁:=extend (X:=xfield u a b f g) ch s sx sy cp cr l (fun i j k=>(w i j k).2.1)
  have q₁:=extend (X:=yfield v c d f g) ch s sx sy cq cr o (fun i j k=>(w i j k).2.2)
  exact ⟨_,_,_,_,_,_,_,_,su,sv,sa,sb,sc,sd,sf,sg,fun x y r=>⟨p₁ _ _ r,q₁ _ _ r⟩⟩

end
end Array101.Lattice
#print axioms Array101.Lattice.classify
