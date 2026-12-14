import ApertureMeridianMax101
/- A zero derivative gives constancy; a nowhere-zero derivative gives injectivity. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {A:Ultra}
    {x y z l r t a b c d e s w p q ε δ:K}
    {u v:Nat→K} {f g:K→K}

theorem Grad.better (h:Grad A f x y) (cp:Supremum K) (v:x<b) (p:0<y) :
    ∃u, Interior x b u ∧ f x<f u := by
  let u:=fun n=>x+tiny K n
  have l:Follows A u x := by
    simpa only [Semiring.add_zero] using approaching (Follows.fixed A x) (tiny_follows cp)
  obtain ⟨a,w,k⟩:=h u l
  obtain ⟨n,i,j,t⟩:=Ultra.exists_at (A.both k (A.both (compare_steps l (Follows.fixed A b) v)
    (compare_steps (Follows.fixed A 0) w p)))
  have up:x<u n:=by have:=tiny_pos K n;unfold u;grind
  have e:=OrderedRing.mul_pos (show 0<u n-x by grind) t
  exact ⟨_,⟨up,j⟩,by grind⟩

theorem Grad.before (h:Grad A f x y) (cp:Supremum K) (v:a<x) (p:y<0) :
    ∃u, Interior a x u ∧ f x<f u := by
  let u:=fun n=>x-tiny K n
  have l:Follows A u x := by
    have q:=(Follows.fixed A x).sub (tiny_follows cp)
    rw [show x-0=x by grind] at q
    exact q
  obtain ⟨c,w,k⟩:=h u l
  obtain ⟨n,i,j,t⟩:=Ultra.exists_at (A.both k (A.both (compare_steps (Follows.fixed A a) l v)
    (compare_steps w (Follows.fixed A 0) p)))
  have up:u n<x:=by have:=tiny_pos K n;unfold u;grind
  have e:=OrderedRing.mul_pos (show 0<x-u n by grind) (show 0< -c n by grind)
  exact ⟨_,⟨j,up⟩,by grind⟩

theorem falls (cp:Supremum K) (lt:a<b)
    (h:∀x,Interval a b x→∃y,y<0 ∧ Grad A f x y) :
    f b≤f a := by
  obtain ⟨x,l,e⟩:=summit cp (Std.le_of_lt lt) (f:=f)
    (A:=A) (by rintro x p;obtain ⟨_,_,k⟩:=h x p;exact k.regular)
  have at_a:x=a := by
    apply Classical.byContradiction
    intro n
    obtain ⟨y,q,z⟩:=h x l
    obtain ⟨u,m,j⟩:=z.before cp (by unfold Interval at l;grind:a<x) q
    have k:=e u (by unfold Interior at m;unfold Interval at *;grind)
    grind
  rw [←at_a]
  exact e b ⟨Std.le_of_lt lt,Std.le_refl _⟩

theorem at_most (cp:Supremum K) (lt:a<b)
    (h:∀x,Interval a b x→Grad A f x 0) : f b≤f a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,p,q⟩:=scale_down (w:=2*(b-a)) (t:=f b-f a) (by grind) (by grind)
  have k:=(falls cp lt (A:=A) (f:=fun x=>f x-d*x)
    fun x w=>⟨_,show 0-(0*x+d*1)<0 by grind,
      (h x w).sub ((Grad.constants A x d).prod (Grad.identity A x))⟩)
  grind

theorem oppositeGrad (h:Grad A f x y) :
    Grad A (fun t=>0-f t) x (0-y) := (Grad.constants A x 0).sub h

theorem level_segment (cp:Supremum K) (lt:a<b)
    (h:∀x,Interval a b x→Grad A f x 0) : f a=f b := by
  have p:=at_most cp lt h
  have q:=at_most cp lt (f:=fun x=>0-f x) (A:=A) (by
    intro x w
    have z:=oppositeGrad (h x w)
    rw [show (0:K)-0=0 by grind] at z
    exact z)
  grind

theorem level (cp:Supremum K)
    (h:∀x,Interior l r x→Grad A f x 0) (v:Interior l r a) (w:Interior l r b) :
    f a=f b := by
  by_cases u:a<b
  · exact level_segment cp u (fun x s=>h x (by unfold Interval at s;unfold Interior at *;grind))
  by_cases q:b<a
  · exact (level_segment cp q (fun x s=>h x (by unfold Interval at s;unfold Interior at *;grind))).symm
  grind

def HasSlope (A:Ultra) (f:K→K) (a b:K) :=
  ∀x,Interval a b x→∃y, y≠0 ∧ Grad A f x y

theorem HasSlope.not_equal (h:HasSlope A f a b) (cp:Supremum K) (lt:a<b)
    (p:Grad A f a y) (d:0<y) : f a≠f b := by
  intro eq
  obtain ⟨u,v,w⟩:=p.better cp lt d
  obtain ⟨x,q,t⟩:=summit cp (Std.le_of_lt lt) (f:=f)
    (A:=A) (by rintro x g;obtain ⟨_,_,j⟩:=h x g;exact j.regular)
  have e:=t u (by unfold Interior at v;unfold Interval;grind)
  have i:a<x:=by unfold Interval at q;grind
  have j:x<b:=by unfold Interval at q;grind
  obtain ⟨y,n,r⟩:=h x q
  by_cases m:0<y
  · obtain ⟨y,z,b⟩:=r.better cp j m
    have w:=t y (by unfold Interior at z;unfold Interval;grind)
    grind
  obtain ⟨y,z,b⟩:=r.before cp i (by grind)
  have w:=t y (by unfold Interior at z;unfold Interval;grind)
  grind

theorem HasSlope.injects (h:HasSlope A f a b) (cp:Supremum K) (lt:a<b) :
    f a≠f b := by
  obtain ⟨y,n,p⟩:=h a ⟨Std.le_refl _,Std.le_of_lt lt⟩
  by_cases m:0<y
  · exact h.not_equal cp lt p m
  have neg:HasSlope A (fun z=>0-f z) a b := by
    intro z t
    obtain ⟨v,r,u⟩:=h z t
    exact ⟨_,show 0-v≠0 by grind,oppositeGrad u⟩
  have r:=neg.not_equal cp lt (oppositeGrad p) (by grind)
  grind

theorem injective (cp:Supremum K)
    (h:∀x,Interior l r x→∃y,y≠0 ∧ Grad A f x y) (v:Interior l r a) (w:Interior l r b)
    (e:f a=f b) : a=b := by
  have sub (p q:K) (i:Interior l r p) (j:Interior l r q) : HasSlope A f p q :=
    fun x m=>h _ (by unfold Interval at m;unfold Interior at *;grind)
  by_cases u:a<b
  · exact False.elim ((sub _ _ v w).injects cp u e)
  by_cases q:b<a
  · exact False.elim ((sub _ _ w v).injects cp q e.symm)
  grind
end
end Aperture101.Sundial
