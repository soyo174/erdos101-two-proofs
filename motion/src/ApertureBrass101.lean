import ApertureCerulean101
/- Forcing a new algebraically independent coordinate at every prescribed jet order. -/
namespace Aperture101.Motion
open Lean.Grind Classical Germ Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {K V I : Type} [Field K] {S T U : K→Prop} {x y z w a b c d e u v i j : K}
  {l r : List K} {k m n : Nat}

open Array101.Swift Meridian
namespace Pendulum
variable {D P Q W:Pen K} {s t:K} {X Y:Role→K} {o p q h:Role}

def steps (D:Pen K) (x y:K) (k:Nat):List K:=
  (List.range k).map (power D x) ++ (List.range k).map (power D y)

def Rise (D:Pen K) (S:K→Prop) (x y:K) (k:Nat):Prop:=
  ¬(Dep (Gen S (steps D x y k)) (power D x k) ∧ Dep (Gen S (steps D x y k)) (power D y k))

theorem inX (D:Pen K) (x y:K) (v:m<k):power D x m∈steps D x y k:=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr v))

theorem inY (D:Pen K) (x y:K) (v:m<k):power D y m∈steps D x y k:=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr v))

theorem rises (ch:Unramified K) (b:Base S) (relay:Relay D S X Y n)
    (line:∀i,Y i=s*X i+t) (d:∀i j:Role,i≠j→X i≠X j)
    (gain:D (cross X)≠0) (i:Role) (f:Free S [X i,Y i]) (a:D.stable S)
    (nn:2*k≤n):Rise D S (X i) (Y i) k:=by
  intro p
  let l:=steps D (X i) (Y i) k
  have e:D.stable (Arena S l):=by
    apply Pen.carry (fun _ h=>Arena.sub _ _ (a h))
    intro z z₀
    rcases List.mem_append.mp z₀ with u|v
    · obtain ⟨j,h,rfl⟩:=List.mem_map.mp u
      have c:=List.mem_range.mp h
      rw [power_next]
      by_cases r:j+1=k
      · rw [r];exact Know.of_dep ch (Gen.base _ _) p.1
      exact Arena.has _ (inX _ _ _ (by omega))
    obtain ⟨j,h,rfl⟩:=List.mem_map.mp v
    have c:=List.mem_range.mp h
    rw [power_next]
    by_cases r:j+1=k
    · rw [r];exact Know.of_dep ch (Gen.base _ _) p.2
    exact Arena.has _ (inY _ _ _ (by omega))
  have h:Arena S l (X i) ∧ Arena S l (Y i):=by
    cases k with
    | zero=>exact ⟨Know.of_dep ch (Gen.base _ _) p.1,Know.of_dep ch (Gen.base _ _) p.2⟩
    | succ j=>exact ⟨Arena.has _ (inX _ _ _ (Nat.succ_pos j)),Arena.has _ (inY _ _ _ (Nat.succ_pos j))⟩
  have c:=no_carry ch b relay line d gain i f e h.1 h.2
  simp only [l,steps,List.length_append,List.length_map,List.length_range] at c
  omega

end Pendulum

end
end Aperture101.Motion
