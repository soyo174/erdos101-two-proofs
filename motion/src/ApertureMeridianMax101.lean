import ApertureGradient101
/- Extrema on a closed interval, from first principles. -/
namespace Aperture101.Sundial
open Lean.Grind Classical Germ Meridian
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] {A:Ultra}
    {x y z l r t a b c d e s w p q ε δ:K}
    {u v:Nat→K} {f g:K→K}

theorem arch (cp:Supremum K) (x:K) : ∃n:Nat,x<(n:K) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,w,t⟩ := cp (fun y:K=>∃n:Nat,y=(n:K)) ⟨_,0,rfl⟩ ⟨x,by
    rintro _ ⟨n,rfl⟩
    have : ¬x<(n:K) := fun d=>no ⟨_,d⟩
    grind⟩
  have := t (v-1) (by
    rintro _ ⟨n,rfl⟩
    have g := w _ ⟨n+1,rfl⟩
    rw [Semiring.natCast_succ] at g
    grind)
  grind

theorem grows (A:Ultra) (cp:Supremum K) (x:K) : A.p (fun n=>x<(n:K)) := by
  obtain ⟨n,u⟩:=arch cp x
  refine A.tails ⟨n,?_⟩
  intro m o
  induction o with
  | refl=>exact u
  | step _ _=>rw [Semiring.natCast_succ];grind

theorem clamp (cp:Supremum K) (h:A.p (fun n=>Interval a b (u n))) :
    ∃x:K,Interval a b x ∧ Follows A u x := by
  obtain ⟨c,_,v,w⟩:=cap a b
  have m:A.p (fun n=>Box c (u n)):=A.more h fun n s=>by
    unfold Interval at s
    unfold Box at *
    grind
  obtain ⟨x,q⟩:=bounded cp m
  exact ⟨x,⟨compare_limit (Follows.fixed A _) q (A.more h fun _ i=>i.1),
    compare_limit q (Follows.fixed A _) (A.more h fun _ i=>i.2)⟩,q⟩

theorem upper (cp:Supremum K) (r:∀x,Interval a b x→Regular A f x) :
    ∃w:K,∀x,Interval a b x→f x≤w := by
  apply Classical.byContradiction
  intro bad
  have pick (n:Nat) : ∃x:K,Interval a b x ∧ (n:K)<f x := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact ⟨n,by
      intro x v; have : ¬(n:K)<f x:=fun w=>no ⟨x,v,w⟩;grind⟩
  obtain ⟨u,m⟩:=Classical.axiomOfChoice pick
  obtain ⟨x,h,w⟩:=clamp cp (A.all fun n=>(m n).1)
  obtain ⟨n,i,j⟩:=Ultra.exists_at (A.both (grows A cp (f x+1))
    (r x h u w 1 OrderedRing.zero_lt_one))
  have k:=(m n).2
  unfold Box at j
  grind

theorem summit (cp:Supremum K) (g:a≤b)
    (r:∀x,Interval a b x→Regular A f x) :
    ∃z,Interval a b z ∧ ∀x,Interval a b x→f x≤f z := by
  let P:=fun y=>∃x,Interval a b x ∧ f x=y
  obtain ⟨l,bnd⟩:=upper cp r
  have m:∃x,P x:=⟨_,a,⟨Std.le_refl _,g⟩,rfl⟩
  obtain ⟨s,t,h⟩:=cp P m ⟨l,by rintro _ ⟨x,p,rfl⟩;exact bnd _ p⟩
  have pick (n:Nat) : ∃x,Interval a b x ∧ s-tiny K n<f x := by
    apply Classical.byContradiction
    intro no
    have b:=h (s-tiny K n) (by
      rintro _ ⟨x,p,rfl⟩
      have : ¬s-tiny K n<f x:=fun w=>no ⟨_,p,w⟩
      grind)
    have:=tiny_pos K n
    grind
  obtain ⟨u,m⟩:=Classical.axiomOfChoice pick
  obtain ⟨x,i,k⟩:=clamp cp (A.all fun n=>(m n).1)
  have d:=compare_limit ((Follows.fixed A s).sub (tiny_follows cp)) (r x i u k)
    (A.all fun n=>Std.le_of_lt (m n).2)
  exact ⟨x,i,fun z p=>Std.le_trans (t _ ⟨z,p,rfl⟩) (by grind)⟩

theorem Regular.opposite (r:Regular A f x) : Regular A (fun y=>0-f y) x :=
  fun u m=>(Follows.fixed A 0).sub (r u m)

theorem trough (cp:Supremum K) (g:a≤b)
    (r:∀x,Interval a b x→Regular A f x) :
    ∃z,Interval a b z ∧ ∀x,Interval a b x→f z≤f x := by
  obtain ⟨z,b,t⟩:=summit cp g (f:=fun y=>0-f y) (fun x h=>(r x h).opposite)
  exact ⟨z,b,fun x i=>by have:=t x i;grind⟩
end
end Aperture101.Sundial
