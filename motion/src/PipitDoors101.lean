import PipitAlign101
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


def Ceiling (D:Pen K) (F:K→Prop) (X Y:Role→K) (k:Nat):Prop:=
  1≤k ∧ D (cross X)=0 ∧
  (∀i, Free F (steps D (X i) (Y i) k)) ∧
  (∀i, Low D F (X i) (Y i) k) ∧
  ((∀i, ¬Rise D F (X i) (Y i) k) ∨ (∀i, Rise D F (X i) (Y i) k)) ∧
  ∀i, ¬Rise D F (X i) (Y i) (k+1)

theorem Calm.growth (h:Calm D F X Y n s t) (v:2*(k+1)≤n) (a:0<k)
    (g:Rise D F (X i) (Y i) k) (o:Role):Rise D F (X o) (Y o) k:=by
  cases k with
  | zero=>omega
  | succ k=>
    by_cases z:k=0
    · subst k;exact h.start o
    have w:¬Low D F (X i) (Y i) k:=by
      intro l
      have low:∀j,Low D F (X j) (Y j) k:=fun j=>(h.align (by omega:2*(k+1)≤n) (by omega) j i).mpr l
      exact h.afterAll (by omega:2*k+1≤n) low i g
    exact (h.wave (by omega:k+1≤n) w g o).2

theorem Calm.roof (h:Calm D F X Y n s t) (v:2*(k+1)≤n) (a:0<k)
    (f:∀i,Free F (steps D (X i) (Y i) k)) (l:Low D F (X o) (Y o) k):
    Ceiling D F X Y k:=by
  have w:∀i,Low D F (X i) (Y i) k:=fun j=>(h.align v a j o).mpr l
  have stop:=h.afterAll (by omega:2*k+1≤n) w
  refine ⟨a,?_,f,w,?_,stop⟩
  · obtain ⟨i,d,_⟩:=spare o o
    obtain ⟨j,e,p⟩:=spare o i
    apply Classical.byContradiction
    intro g
    exact h.small o i j (seven h.ch h.base h.relay h.col h.diff g h.pos h.stable
      v d e p l (h.five _ _ _ d e p))
  by_cases u:Rise D F (X o) (Y o) k
  · exact .inr (h.growth v a u)
  exact .inl (fun i r=>u (h.growth v a r o))

theorem Calm.arrangement (h:Calm D F X Y n s t) (v:2*(m+1)≤n):
    (∀i,Free F (steps D (X i) (Y i) (m+1))) ∨ ∃k,k≤m ∧ Ceiling D F X Y k:=by
  induction m with
  | zero=>exact .inl h.pos
  | succ m ih=>
    rcases ih (by omega) with f|⟨k,w,a⟩
    · by_cases g:∀o,¬Low D F (X o) (Y o) (m+1)
      · exact .inl (fun o=>advance h.base (f _) (g o))
      right
      apply Classical.byContradiction
      intro r
      exact g (fun i l=>r ⟨_,Nat.le_refl _,h.roof v (by omega) f l⟩)
    exact .inr ⟨k,by omega,a⟩

theorem Ceiling.stationary (h:Calm D F X Y n s t) (roof:Ceiling D F X Y k):
    ∀o, D.stable (Arena F (steps D (X o) (Y o) (k+1))) ∧
      ∀v, Arena F (steps D (X o) (Y o) (k+1)) (power D (X o) v) ∧
          Arena F (steps D (X o) (Y o) (k+1)) (power D (Y o) v):=by
  intro o
  obtain ⟨p,x,y⟩:=h.toBoard.freezes (roof.2.2.2.2.2 o)
  exact ⟨p,fun v=>⟨iter_inside p x v,iter_inside p y v⟩⟩

end
end Array101.Pipit
#print axioms Array101.Pipit.Calm.arrangement