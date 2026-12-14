import AperturePrices101
/- An antiderivative on an arbitrary open interval, requiring no endpoint bounds. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {A:Ultra}
    {x y z l r t a b c d e s w p q ε δ:K}
    {u v:Nat→K} {f g:K→K}

theorem Regular.near (h:Regular A f x) (cp:Supremum K) (e:0<ε) :
    ∃δ:K,0<δ ∧ ∀z,Box δ (z-x)→Box ε (f z-f x) := by
  apply Classical.byContradiction
  intro no
  have pick (n:Nat):∃z,Box (tiny K n) (z-x) ∧ ¬Box ε (f z-f x) := by
    apply Classical.byContradiction
    intro b
    exact no ⟨_,tiny_pos K n,fun z p=>Classical.byContradiction fun m=>b ⟨z,p,m⟩⟩
  obtain ⟨u,r⟩:=Classical.axiomOfChoice pick
  have q : Follows A u x := by
    intro δ d
    exact A.more ((tiny_follows cp) δ d)
      (fun n v=>(r n).1.widen (by unfold Box at v;grind))
  obtain ⟨n,p⟩:=Ultra.exists_at (h u q ε e)
  exact (r n).2 p

def SmoothOn (A:Ultra) (f:K→K) (l r:K) := ∀x,Interior l r x→Regular A f x
def primitive (f:K→K) (a x:K) := if a≤x then fare f a x else 0-fare f x a

omit [OrderedRing K] in
theorem SmoothOn.segment (h:SmoothOn A f l r)
    (i:Interior l r a) (j:Interior l r b) : RegularOn A f a b :=
  fun x s=>h x (by unfold Interval at s;unfold Interior at *;grind)

theorem SmoothOn.incr (h:SmoothOn A f l r) (cp:Supremum K) (o:Interior l r a)
    (i:Interior l r x) (j:Interior l r y) (e:x≤y) :
    primitive f a y - primitive f a x = fare f x y := by
  unfold primitive
  split
  · rename_i g
    split
    · rename_i d
      have:=fare_sum cp d e (h.segment o j)
      grind
    rename_i d
    have:=fare_sum cp (show x≤a by grind) g (h.segment i j)
    grind
  rename_i g
  rw [if_neg (show ¬a≤x by grind)]
  have:=fare_sum cp e (show y≤a by grind) (h.segment i o)
  grind

def tangent (f:K→K) (a x y:K) :=
  if y=x then f x else (primitive f a y-primitive f a x)*(y-x)⁻¹

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in

theorem incr_tangent (f:K→K) (a x y:K) :
    primitive f a y-primitive f a x=(y-x)*tangent f a x y := by
  unfold tangent
  split
  · grind
  rename_i e
  have:=Field.inv_mul_cancel (show y-x≠0 by grind)
  grind

theorem SmoothOn.local_bound (h:SmoothOn A f l r) (cp:Supremum K)
    (i:Interior l r a) (j:Interior l r b) (e:a<b)
    (hull:∀t,Interval a b t→Box ε (f t-w))
    (p:fare f a b=(b-a)*s) : Box ε (s-w) := by
  obtain ⟨u,v,d,k,b₁,b₂⟩:=fare_bounds cp (Std.le_of_lt e) (h.segment i j)
  have y:=hull u d
  have z:=hull v k
  have c:0<b-a:=by grind
  have l:f u≤s := Variation.drop_right c (by grind)
  have r:s≤f v := Variation.drop_right c (by grind)
  unfold Box at *
  grind

theorem SmoothOn.grad (h:SmoothOn A f l r) (cp:Supremum K)
    (o:Interior l r a) (i:Interior l r x) :
    Grad A (primitive f a) x (f x) := by
  intro u p
  refine ⟨fun n=>tangent f a x (u n),?_,A.all fun _=>incr_tangent ..⟩
  intro ε e
  obtain ⟨δ,d,q⟩:=(h _ i).near cp e
  refine A.more (A.both (p _ d) (lives p i)) ?_
  rintro n ⟨g,j⟩
  have z:=incr_tangent f a x (u n)
  by_cases lt:x<u n
  · rw [h.incr cp o i j (Std.le_of_lt lt)] at z
    exact h.local_bound cp i j lt (fun t m=>q _ (by unfold Interval at m;unfold Box at *;grind)) z
  by_cases gt:u n<x
  · have k:=h.incr cp o j i (Std.le_of_lt gt)
    exact h.local_bound cp j i gt (fun t m=>q _ (by unfold Interval at m;unfold Box at *;grind))
      (show fare f (u n) x=(x-u n)*tangent f a x (u n) by grind)
  change Box ε (tangent f a x (u n)-f x)
  rw [tangent,if_pos (show u n=x by grind)]
  unfold Box
  grind

theorem SmoothOn.distinct (h:SmoothOn A f l r) (cp:Supremum K)
    (o:Interior l r a) (p:∀x,Interior l r x→f x≠0)
    (i:Interior l r x) (j:Interior l r y)
    (e:primitive f a x=primitive f a y) : x=y :=
  injective cp (fun z k=>⟨_,p z k,h.grad cp o k⟩) i j e
end
end Aperture101.Sundial
