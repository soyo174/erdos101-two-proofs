import ApertureWharf101
import PipitDoors101
/- A common finite-type stop and sevenfold dependence make the four jet blocks determined by each pair. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}


open Array101.Swift Meridian
namespace Harbor
open Census Pendulum Array101.Sail
open CapAD101 (Quad)
open CapVal101 CapViewAD101 Array101.Hol
open Array101.OrderCut hiding pick
open Glint
open Array101.Hol.Physical (Cages Barrier)
open Array101.Abel (NoCode)
variable {A B:Ultra} {J:Deck V} {R:K}
  {X Y:Role→K} {D:Pen K} {s t:K} {i j o:Role}
  {P Q:Nat→Prop} {l₀:List (Nat→K)} {u₀:Nat→ChartCoef K}
  {d h:Nat} {L:Role→List (Nat→V→K)}

open Array101.Pipit

theorem up_closure (c:Calm D S X Y n s t) (q:Ceiling D S X Y k)
    (km:k≤m) (i:Role):D.stable (Arena S (steps D (X i) (Y i) (m+1))):=by
  have u:steps D (X i) (Y i) (k+1)⊆steps D (X i) (Y i) (m+1):=by
    intro z e
    rcases List.mem_append.mp e with r|r
    · obtain ⟨p,a,rfl⟩:=List.mem_map.mp r
      exact inX _ _ _ (Nat.lt_of_lt_of_le (List.mem_range.mp a) (Nat.succ_le_succ km))
    obtain ⟨p,a,rfl⟩:=List.mem_map.mp r
    exact inY _ _ _ (Nat.lt_of_lt_of_le (List.mem_range.mp a) (Nat.succ_le_succ km))
  have a:= (Ceiling.stationary c q i).2
  apply Pen.carry (fun _ h=>Arena.sub _ _ (c.stable h))
  intro z h
  apply slower u
  rcases List.mem_append.mp h with r|r
  · obtain ⟨p,_,rfl⟩:=List.mem_map.mp r
    rw [power_next];exact (a _).1
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp r
  rw [power_next];exact (a _).2

theorem up_union (u:D.stable S) (a:D.stable (Arena S l)) (b:D.stable (Arena S r)):
    D.stable (Arena S (l++r)):=by
  apply Pen.carry (fun _ h=>Arena.sub _ _ (u h))
  intro x h
  rcases List.mem_append.mp h with e|e
  · exact slower (List.subset_append_left _ _) (a (Arena.has _ e))
  exact slower (List.subset_append_right _ _) (b (Arena.has _ e))

theorem small_fill (c:Calm D S X Y n s t) (d:i≠j)
    (e:D.stable (Arena S l)) (p:Arena S l (X i)) (q:Arena S l (Y i))
    (f:Arena S l (X j)) (g:Arena S l (Y j)) (o:Role):
    Arena S l (X o) ∧ Arena S l (Y o):=by
  have b:Base (Arena S l):=Know.base _
  have z:X i-X j≠0:=by have a:=c.diff _ _ d; grind
  have a:Arena S l s:=by
    have u:=b.mul (b.sub q g) (b.inv (b.sub p f) z)
    have eq:(Y i-Y j)*(X i-X j)⁻¹=s:=by
      have h:=Field.mul_inv_cancel z
      rw [c.col,c.col];grind only
    rw [eq] at u;exact u
  have r:Arena S l t:=by
    have u:=b.sub q (b.mul a p)
    rw [show Y i-s*X i=t by rw [c.col];grind] at u
    exact u
  have v:Dep (Gen S [s,t,D s,D t,X i,X j]) (X o):=by
    apply Classical.byContradiction
    intro no
    exact c.small i j o (add_last c.base (c.six d) no)
  have z':Below (Gen S [s,t,D s,D t,X i,X j]) (Arena S l):=by
    apply Gen.into b (Arena.sub _ _)
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact r
    · exact e a
    · exact e r
    · exact p
    exact f
  have y:Arena S l (X o):=Know.into z' (Know.of_dep c.ch (Gen.base _ _) v)
  rw [c.col]
  exact ⟨y,b.add (b.mul a y) r⟩

theorem stopped_joint (c:Calm D S X Y n s t) (q:Ceiling D S X Y k)
    (km:k≤m) (i j:Role) (d:i≠j) (o:Role):
    ∀x∈steps D (X o) (Y o) (m+1),
      Dep (Gen S (steps D (X i) (Y i) (m+1)++steps D (X j) (Y j) (m+1))) x:=by
  have u:=up_union c.stable (up_closure c q km i) (up_closure c q km j)
  obtain ⟨p,t⟩:=small_fill c d u
    (Arena.has _ (List.mem_append_left _ (inX D (X i) (Y i) (m:=0) (Nat.zero_lt_succ m))))
    (Arena.has _ (List.mem_append_left _ (inY D (X i) (Y i) (m:=0) (Nat.zero_lt_succ m))))
    (Arena.has _ (List.mem_append_right _ (inX D (X j) (Y j) (m:=0) (Nat.zero_lt_succ m))))
    (Arena.has _ (List.mem_append_right _ (inY D (X j) (Y j) (m:=0) (Nat.zero_lt_succ m)))) o
  intro x r
  apply Know.dep c.ch (Gen.base _ _)
  rcases List.mem_append.mp r with h|h
  · obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
    exact iter_inside u p a
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp h
  exact iter_inside u t a
end Harbor
end
end Aperture101.Motion
