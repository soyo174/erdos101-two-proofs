import ApertureBridgework101
/- A three-role line identity specializes to all segments, including vertical lines and coincident endpoints. -/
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

variable {L M:Role→K×K→K}

theorem folded (j k l:Jet K) {s m t:K}
    (J:j.dy=s*j.dx+m*(x-t)) (K':k.dy=s*k.dx+m*(x+a-t))
    (L':l.dy=s*l.dx+m*(x+d*a-t)) (q:b=s*a):
    a*(l.dy-(1-d)*j.dy-d*k.dy)=b*(l.dx-(1-d)*j.dx-d*k.dx):=by
  rw [q,L',J,K'];grind

theorem Pattern.oriented (h:Pattern H r₁ L M) (x y a b d:K)
    (n:r₁ (x,y)≠0) (o:r₁ (x+a,y+b)≠0) (u:r₁ (x+d*a,y+d*b)≠0):
    a*(fraction (M .C) r₁ (x+d*a) (y+d*b)-(1-d)*fraction (M .A) r₁ x y-
      d*fraction (M .B) r₁ (x+a) (y+b))=
    b*(fraction (L .C) r₁ (x+d*a) (y+d*b)-(1-d)*fraction (L .A) r₁ x y-
      d*fraction (L .B) r₁ (x+a) (y+b)):=by
  obtain ⟨j,l,f,g,t,p,hx,hy,hb,hv,hc,hw,gs⟩:=H.parameters
  let P:List (K×K):=[(j,x),(l,y),(f,a),(g,b),(t,d)]
  have j₀:Braid H.T P j x:=.atom (by simp [P])
  have l₀:Braid H.T P l y:=.atom (by simp [P])
  have f₀:Braid H.T P f a:=.atom (by simp [P])
  have g₀:Braid H.T P g b:=.atom (by simp [P])
  have t₀:Braid H.T P t d:=.atom (by simp [P])
  have a₀:=h.grid .A (by intro e;cases e)
  have b₀:=h.grid .B (by intro e;cases e)
  have c₀:=h.grid .C (by intro e;cases e)
  rw [hx,hy] at a₀
  rw [hb,hv] at b₀
  rw [hc,hw] at c₀
  obtain ⟨X,Y⟩:=a₀.stays j₀ l₀ n
  obtain ⟨Z,W⟩:=b₀.stays (j₀.add H.base f₀) (l₀.add H.base g₀) o
  obtain ⟨U,V⟩:=c₀.stays (j₀.add H.base (t₀.mul f₀)) (l₀.add H.base (t₀.mul g₀)) u
  have D:=t₀.stay H.base
  have D':=((Braid.lit H.base.one).sub t₀).stay H.base
  apply Stay.conclude H.base (P:=P) p
    ((f₀.stay H.base).mul ((V.sub (D'.mul Y)).sub (D.mul W)))
    ((g₀.stay H.base).mul ((U.sub (D'.mul X)).sub (D.mul Z)))
  obtain ⟨m,F⟩:=H.affine
  exact folded (s:=H.s) (m:=m) (x:=j) (t:=H.x .D) _ _ _
    (by rw [←hx];exact F .A (by intro e;cases e))
    (by rw [←hb];exact F .B (by intro e;cases e))
    (by rw [←hc];exact F .C (by intro e;cases e)) gs

theorem translated (s:Base S) (p:Free S [x,y]) (a:S u) (b:S v):Free S [x+u,y+v]:=by
  apply rank_transport (r:=[x+u,y+v]) s p (Nat.le_refl 2)
  let r:=[x+u,y+v]
  have A:Gen S r (x+u):=Gen.has _ (by simp [r])
  have B:Gen S r (y+v):=Gen.has _ (by simp [r])
  have X:=(Gen.base S r).sub A (Gen.sub S r a)
  have Y:=(Gen.base S r).sub B (Gen.sub S r b)
  rw [show x+u-u=x by grind] at X
  rw [show y+v-v=y by grind] at Y
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact X
  exact Y

theorem agree (s:Base S) (v:Free S [x,y]) (a:Coeff S p) (b:Coeff S q)
    (m:r₁ (x,y)≠0) (h:fraction p r₁ x y=fraction q r₁ x y):
    fraction p r₁=fraction q r₁:=by
  unfold fraction at h
  have t:=Field.mul_inv_cancel m
  have e:p (x,y)-q (x,y)=0:=by grind
  funext u w
  unfold fraction
  have k:p (u,w)-q (u,w)=0:=(a.sub b).rigid s v e _
  grind

theorem Pattern.agrees (h:Pattern H r₁ L M):
    fraction (L .C) r₁=fraction (L .A) r₁ ∧ fraction (L .C) r₁=fraction (L .B) r₁ ∧
    fraction (M .C) r₁=fraction (M .A) r₁ ∧ fraction (M .C) r₁=fraction (M .B) r₁:=by
  have a:=h.grid .A (by intro e;cases e)
  have b:=h.grid .B (by intro e;cases e)
  have c:=h.grid .C (by intro e;cases e)
  let x:=H.x .A
  let y:=H.y .A
  have g:Free H.T [x,y]:=H.member .A (by intro e;cases e)
  have gx:=translated H.base g H.base.one H.base.zero
  have gy:=translated H.base g H.base.zero H.base.one
  have o:r₁ (x,y)≠0:=a.nz
  have n:=Motion.across H.base gx a.den o
  have m:=Motion.across H.base gy a.den o
  have f₀:=h.oriented x y 1 0 0 o n (by simpa only [Semiring.zero_mul,Semiring.add_zero] using o)
  have f₁:=h.oriented x y 1 0 1 o n (by simpa only [Semiring.one_mul] using n)
  have g₀:=h.oriented x y 0 1 0 o m (by simpa only [Semiring.zero_mul,Semiring.add_zero] using o)
  have g₁:=h.oriented x y 0 1 1 o m (by simpa only [Semiring.one_mul] using m)
  simp only [Semiring.zero_mul,Semiring.add_zero,Semiring.one_mul] at f₀ f₁ g₀ g₁ gx gy m n
  exact ⟨agree H.base g c.px a.px o (by grind),agree H.base gy c.px b.px m (by grind),
    agree H.base g c.py a.py o (by grind),agree H.base gx c.py b.py n (by grind)⟩

theorem Pattern.line (h:Pattern H r₁ L M):Line r₁ (fraction (L .C) r₁) (fraction (M .C) r₁):=by
  intro x y a b d m n o
  have w:=h.oriented x y a b d m n o
  obtain ⟨s,t,u,v⟩:=h.agrees
  rw [←s,←t,←u,←v] at w
  exact w

end
end Aperture101.Motion
