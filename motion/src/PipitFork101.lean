import PipitShare101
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


def FiniteType (D:Pen K) (F:K→Prop) (X Y:Role→K) (r:Nat):Prop:=
  ∀i:Role,∃m:Nat,m≤r ∧ D.stable (Arena F (steps D (X i) (Y i) m)) ∧
      ∀v:Nat,Dep (Gen F (steps D (X i) (Y i) m)) (power D (X i) v) ∧
         Dep (Gen F (steps D (X i) (Y i) m)) (power D (Y i) v)

theorem Board.long (h:Board D F X Y n s t) (nn:2*k≤n) (hyp:¬FiniteType D F X Y (2*k))
    (i:Role) (q:m≤k):Rise D F (X i) (Y i) m:=by
  intro b
  apply hyp
  intro j
  obtain ⟨a,l,p⟩:=h.finite (by omega:2*m≤n) (i:=i) (fun a=>a b) j
  exact ⟨a,by omega,p⟩

theorem Board.both (h:Board D F X Y n s t) (nn:2*k≤n) (hyp:¬FiniteType D F X Y (2*k))
    (d:j≠o) (f:Free F [s,t,X i,X j,X o]) (b:¬Free F [s,t,D s,D t,X i,X j,X o]):
    Free F (steps D (X i) (Y i) k):=by
  have r:=fun (j:Role) (m:Nat)=>h.long (m:=m) nn hyp j
  clear hyp
  induction k with
  | zero=>exact .nil
  | succ k ih=>
    refine advance h.base (ih (by omega) (fun j m a=>r j m (by omega))) ?_
    intro n
    exact b (h.seven d (by omega:k+1≤_) (r j 1 (by omega)) (r o 1 (by omega))
        (r j (k+1) (by omega)) (r o (k+1) (by omega)) n f)

theorem Board.fork (h:Board D F X Y n s t) (nn:2*k≤n)
    (d₁:i≠j) (d₂:i≠o) (d₃:j≠o)
    (f:Free F [s,t,X i,X j,X o]) (b:¬Free F [s,t,D s,D t,X i,X j,X o]):
    FiniteType D F X Y (2*k) ∨
      (Free F (steps D (X i) (Y i) k) ∧ Free F (steps D (X j) (Y j) k) ∧
       Free F (steps D (X o) (Y o) k)):=by
  by_cases hyp:FiniteType D F X Y (2*k)
  · exact .inl hyp
  right
  refine ⟨h.both nn hyp d₃ f b,h.both nn hyp d₂ ?_ ?_,h.both nn hyp d₁ ?_ ?_⟩
  · apply rank_transport h.base f (by simp)
    intro i m;apply Gen.has;simp at m ⊢;grind
  · intro g;apply b;apply rank_transport h.base g (by simp)
    intro i m;apply Gen.has;simp at m ⊢;grind
  · apply rank_transport h.base f (by simp)
    intro i m;apply Gen.has;simp at m ⊢;grind
  intro g;apply b;apply rank_transport h.base g (by simp)
  intro i m;apply Gen.has;simp at m ⊢;grind

end
end Array101.Pipit
#print axioms Array101.Pipit.Board.fork