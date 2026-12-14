import ApertureRamify101
/- Any fixed word of pencil shifts acts by a permutation. Uniform bounded crossing distance on the safe set. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation Germ
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K]
    {W : List (Quad V)} {i : V} {j : Quad V→V} {e f : Quad V}
    {B D k n : Nat} {r : Sheet V K B D}

variable {H : Nat}

def act (r : Sheet V K B D) : List Key→Quad V→Quad V
  | [],e=>e
  | c::w,e=>act r w (move r c 1 e)

def cost : Nat→List Key→Nat
  | _,[] => 4
  | H,_::w => H+4+cost (16*H) w

omit [OrderedRing K] in
theorem same_law (r : Sheet V K B D) (w : List Key) (f:Quad V→Nat) :
    mass r.W (fun e=>f (act r w e))=mass r.W f := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    exact (stat r c 1 (fun e=>f (act r w e))).trans ih

omit [OrderedRing K] in
theorem still (w : List Key) (m:e∈r.W) : act r w e∈r.W := by
  induction w generalizing e with
  | nil => exact m
  | cons c _ ih => exact ih (keep r c _ m)

omit [OrderedRing K] in
theorem repeated (r : Sheet V K B D) (m : e∈r.W) (c:Key) (k:Nat) :
    act r (List.replicate k c) e=move r c k e := by
  induction k generalizing e with
  | zero =>
    rw [List.replicate_zero,act]
    unfold move;split
    · exact (turn_id _ m).symm
    obtain ⟨a,b⟩ := backward r (chosen c.1) 0 m
    exact b.symm.trans (turn_id _ a)
  | succ k ih =>
    rw [List.replicate_succ,act,ih (keep _ _ _ m)]
    unfold move;split
    · exact advance m k
    exact retreat m k

omit [OrderedRing K] in
theorem Stable.short (a : Stable r H e) (c:Key) (k:Nat) :
    gap r e (move r c k e) ≤ k*H+4 :=
  Nat.le_of_not_gt (fun p=>a 0 ⟨c,k,p⟩)

omit [OrderedRing K] in
theorem Stable.next (a : Stable r H e) (c:Key) : Stable r (16*H) (move r c 1 e) :=
  fun n h=>a (n+1) (.inr ⟨c,h⟩)

theorem Stable.along (a : Stable r H e) (m:e∈r.W) (w : List Key) :
    gap r e (act r w e) ≤ cost H w := by
  induction w generalizing e H with
  | nil =>
    exact Horizon.close_self r.all.arena.graph r.all.thin r.all.arena.shines
      r.all.arena.gap (r.all.sub.subset m)
  | cons c w ih =>
    rw [act,cost]
    have small := a.short c 1
    rw [Nat.one_mul] at small
    exact Nat.le_trans (Radar.triangle _ _ _ _ _ _ (move r c 1 e))
      (Nat.add_le_add small (ih (a.next c) (keep _ _ _ m)))

def budget (D p:Nat) := p*(16*(4+8*D))+1

theorem select (r : Sheet V K B D) (P:Quad V→Prop) (p:Nat)
    (few : r.W.length ≤ p*(part r.W P).length) (pos:0<r.W.length) :
    ∃e∈r.W, P e ∧ Stable r (budget D p) e := by
  apply Classical.byContradiction
  intro no
  have d : part r.W P⊆part r.W (fun e=>¬ Stable r (budget D p) e) := by
    intro e he
    obtain ⟨q,g⟩ := mem.mp he
    exact mem.mpr ⟨q,fun u=>no ⟨e,q,g,u⟩⟩
  have m := (cell (r.all.arena.graph.nd.sublist r.all.sub)).length_le_of_subset d
  have t := Nat.le_trans few (Nat.mul_le_mul_left p m)
  have h := Nat.le_trans (Nat.mul_le_mul_left (budget D p) t)
    (show budget D p*(p*(part r.W (fun e=>¬Stable r (budget D p) e)).length)
      ≤ p*(16*((4+8*D)*r.W.length)) by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (unsafe_bound _ _))
  rw [budget,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h
  omega


theorem survive (r : Sheet V K B D) (P:Quad V→Prop) (p:Nat)
    (few : r.W.length ≤ p*(part r.W P).length) :
    r.W.length ≤ 2*p*(part r.W (fun e=>P e ∧ Stable r (budget D (2*p)) e)).length := by
  let C := 16*(4+8*D)
  let H := budget D (2*p)
  let bad := fun e=>¬Stable r H e
  have n : (2*p*C)*(part r.W bad).length ≤ C*r.W.length := by
    rw [show C*r.W.length = 16*((4+8*D)*r.W.length) from Nat.mul_assoc _ _ _]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (unsafe_bound r H)
  rw [Nat.mul_comm (2*p) C,Nat.mul_assoc] at n
  have u := Nat.le_of_mul_le_mul_left n (by unfold C;omega)
  have s := Radar.count_union (p:=P) (q:=fun e=>P e∧Stable r H e) (w:=bad)
    r.W (fun i _ a=>by unfold bad;by_cases g:Stable r H i;exact .inl ⟨a,g⟩;exact .inr g)
  have b := Nat.le_trans (Nat.mul_le_mul_left 2 few)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_left _ s)
  rw [Nat.mul_add] at b
  change r.W.length ≤ 2*p*(part r.W (fun e=>P e ∧ Stable r H e)).length
  omega

end
end Aperture101.Meridian
