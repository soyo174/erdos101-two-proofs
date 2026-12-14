import ApertureDock101
/- The field of boardwise parameters is algebraically closed in the row ultrapower and stable under all boardwise derivations. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Sail Meridian
open CapAD101 (Quad)
open CapVal101 CapViewAD101
open Array101.Hol
open Array101.OrderCut hiding pick
variable {A B:Ultra} {P Q:Nat→Prop}
namespace Census

variable {τ σ:Nat→Nat} {L M:List (Nat→K)} {g h:Nat→K} {z₀:Cloud A K}

omit [Field K] in
theorem sequence_coeff {l:List (Cloud A K)} (h:∀x∈l,fiber A τ x):
    ∃q:List (Nat→K),l=q.map (fun f=>mk A (rest f τ)):=by
  induction l with
  | nil=>exact ⟨[],rfl⟩
  | cons x l ih=>
    obtain ⟨f,rfl⟩:=h x (by simp)
    obtain ⟨q,rfl⟩:=ih (fun _ m=>h _ (List.mem_cons_of_mem _ m))
    exact ⟨f::q,rfl⟩

theorem monic_pull (A:Ultra) (τ:Nat→Nat) (g:Nat→K) (l:List (Nat→K)):
    monic (l.map (fun f=>mk A (rest f τ))) (mk A g)=
      mk A (fun n=>monic (l.map (fun f=>f (τ n))) (g n)):=by
  induction l with
  | nil=>rfl
  | cons f l ih=>rw [List.map_cons,monic,ih];rfl

theorem algebraic (A:Ultra) (τ:Nat→Nat) (z:Cloud A K) (h:Dep (fiber A τ) z):
    fiber A τ z:=by
  obtain ⟨g,rfl⟩:=Quotient.exists_rep z
  change Dep _ (mk A g) at h
  obtain ⟨m,j⟩:=h
  obtain ⟨r,v,p⟩:=represent (ground _ _) j
  obtain ⟨l,rfl⟩:=sequence_coeff v
  rw [monic_pull,show mk A g^m-mk A g^m=0 by grind] at p
  have small:= (agree_iff A (fun n=>monic (l.map (fun f=>f (τ n))) (g n)) (fun _=>0)).mp p
  let roots (k:Nat):=root_list (l.map (fun f=>f k))
  let list (k:Nat):=(roots k).choose
  obtain ⟨i,_,u⟩:=A.some (List.range l.length) (fun n i=>(list (τ n))[i]?=some (g n)) (by
    apply A.more small
    intro n m
    have q:g n∈list (τ n):=(roots _).choose_spec.2 (g n) m
    obtain ⟨i,b⟩:=List.mem_iff_getElem?.mp q
    obtain ⟨e,_⟩:=List.getElem?_eq_some_iff.mp b
    have len:(list (τ n)).length≤l.length:=by
      have y:=(roots (τ n)).choose_spec.1
      exact Nat.le_trans y (Nat.le_of_eq (List.length_map _))
    exact ⟨i,List.mem_range.mpr (Nat.lt_of_lt_of_le e len),b⟩)
  refine ⟨fun n=>(list n)[i]?.getD 0,(agree_iff _ _ _).mpr (A.more u ?_)⟩
  intro n v
  change (list (τ n))[i]?.getD 0=g n
  rw [v];rfl

abbrev All (K:Type):K→Prop:=fun _=>True

theorem total : Base (All K) where
  zero:=trivial
  one:=trivial
  sub:=fun _ _=>trivial
  mul:=fun _ _=>trivial
  inv:=fun _ _=>trivial

def move (A:Ultra) (τ:Nat→Nat) (d:Nat→Diff (All K)) (x:Cloud A K):Cloud A K:=
  Quotient.liftOn x (fun f=>mk A (fun n=>(d (τ n)).fn (f n))) (by
    intro f g h
    exact (agree_iff _ _ _).mpr (A.more ((agree_iff A f g).mp (Quotient.sound h))
      (fun n a=>congrArg (d (τ n)).fn a)))

def dial (A:Ultra) (τ:Nat→Nat) (d:Nat→Diff (All K)):Diff (All (Cloud A K)) where
  fn:=move A τ d
  val:=fun _=>trivial
  sub:=by
    intro x y _ _
    obtain ⟨f,rfl⟩:=Quotient.exists_rep x
    obtain ⟨g,rfl⟩:=Quotient.exists_rep y
    exact right A (fun n=>(d (τ n)).fn (f n-g n))
      (fun n=>(d (τ n)).fn (f n)-(d (τ n)).fn (g n))
      (fun n=>(d (τ n)).sub trivial trivial)
  mul:=by
    intro x y _ _
    obtain ⟨f,rfl⟩:=Quotient.exists_rep x
    obtain ⟨g,rfl⟩:=Quotient.exists_rep y
    exact right A (fun n=>(d (τ n)).fn (f n*g n))
      (fun n=>(d (τ n)).fn (f n)*g n+f n*(d (τ n)).fn (g n))
      (fun n=>(d (τ n)).mul trivial trivial)

theorem stable (d:Nat→Diff (All K)) (x:Cloud A K) (h:fiber A τ x):
    fiber A τ ((dial A τ d).fn x):=by
  obtain ⟨f,rfl⟩:=h
  exact ⟨fun n=>(d n).fn (f n),rfl⟩

end Census

end
end Aperture101.Motion
