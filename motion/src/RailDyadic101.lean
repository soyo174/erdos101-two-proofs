import RailSweep101
namespace Array101.Rail
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (charge box cleanBox cntSplit selected box_length mem_box)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {P F : List (K×K)} {E T : List (Edge K)}
  {e f g i : Edge K} {v w : K×K} {u s t : K} {a : Bool}

variable {b H M U x y : Nat} {cost : K×K → Nat}

def due (H M b U : Nat) := 48*b*H*M*min (b*M) U
def purse (H M b U : Nat) := 96*(H*M)^2+60*b*H*M*U

theorem one_scale (bp : 0<b) (tiny : U≤2*b*M)
    (price : 3*b^3*x≤b^2*H+H^2) (low : y≤x*U^2) :
    b*y+due H M b U ≤ purse H M b U := by
  have a : U^2≤2*b*M*U := by rw [Nat.pow_two];exact Nat.mul_le_mul_right _ tiny
  have ab : U^2≤(2*b*M)^2 := Nat.pow_le_pow_left tiny _
  have u := Nat.mul_le_mul_right (U^2) price
  rw [Nat.add_mul] at u
  have w := Nat.le_trans u (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ ab))
  rw [Nat.mul_assoc _ x] at w
  have j := Nat.le_trans (Nat.mul_le_mul_left (3*b^3) low) w
  have k : 3*(b*y) ≤ 2*b*H*M*U+4*(H*M)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos bp (n:=2))
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans j (Nat.le_of_eq ?_)) <;> grind
  have r : due H M b U ≤ 48*b*H*M*U := Nat.mul_le_mul_left _ (Nat.min_le_right ..)
  unfold purse
  rw [show 60*b*H*M*U=60*(b*H*M*U) by grind]
  rw [show 48*b*H*M*U=48*(b*H*M*U) by grind] at r
  rw [show 2*b*H*M*U=2*(b*H*M*U) by grind] at k
  omega

theorem bridge (tiny : 2*b*M≤U)
    (fee : b*x ≤48*b^2*H*M^2+48*(H*M)^2)
    (paid : 2*b*y+due H M (2*b) U ≤ purse H M (2*b) U) :
    b*(x+y)+due H M b U ≤ purse H M b U := by
  unfold purse due at *
  have z : b*M≤U := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) tiny
  rw [Nat.min_eq_left tiny] at paid
  rw [Nat.min_eq_left z]
  have z := Nat.add_le_add (Nat.mul_le_mul_left 2 fee) paid
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  grind

theorem split_price (cost : K×K → Nat) (np:P.Nodup) (nf:F.Nodup) (bp:0<b)
    (high : ∀p∈P,6*b≤visits F p) (upper : ∀p∈P,cost p≤U^2)
    (per : ∀p∈P,cost p≤(visits F p*M)^2) (n:Nat)
    (prog : U < n + b*M) :
    b*total P cost + due F.length M b U ≤ purse F.length M b U := by
  induction n generalizing b P with
  | zero =>
    exact one_scale bp (by rw [Nat.mul_assoc];omega) (rich np nf bp high) (total_le _ _ _ upper)
  | succ n ih =>
    by_cases tiny : U≤2*b*M
    · exact one_scale bp tiny (rich np nf bp high) (total_le _ _ _ upper)
    by_cases mn : M=0
    · have z := total_le P cost 0 (by intro p h;simpa [mn] using per _ h)
      simp [mn,due,purse,show total P cost=0 by omega]
    let ok := fun p => 6*(2*b)≤visits F p
    let A := Hol.select P ok
    let B := Hol.select P (fun p => ¬ok p)
    have p : 0<b*M := Nat.mul_pos bp (by omega)
    have z := ih (P:=A) (b:=2*b) (np.filter _) (by omega)
      (fun _ h => (select_in h).2) (fun _ h => upper _ (select_in h).1)
      (fun _ h => per _ (select_in h).1) (by rw [Nat.mul_assoc];omega)
    rw [← Abel.sumPart P ok cost,Nat.add_comm (total A cost)]
    refine bridge (Nat.le_of_not_lt (by omega)) ?_ z
    have m : total B cost ≤ B.length*(6*(2*b)*M)^2 := by
      apply total_le
      intro q h
      obtain ⟨a,i⟩ := select_in h
      exact Nat.le_trans (per q a)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_ge i))) _)
    have r := rich (P:=B) (np.filter _) nf bp (fun _ h => high _ (select_in h).1)
    refine Nat.le_trans (Nat.mul_le_mul_left _ m) ?_
    have d := Nat.mul_le_mul_left (48*M^2) r
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans d (Nat.le_of_eq ?_)) <;> grind

theorem cheap (cost : K×K → Nat) (np:P.Nodup) (nf:F.Nodup) (bp:0<b)
    (high : ∀p∈P,6*b≤visits F p)
    (upper : ∀p∈P,b^2*cost p≤(F.length*M)^2)
    (per : ∀p∈P,cost p≤(visits F p*M)^2) :
    b*total P cost ≤ 216*(F.length*M)^2 := by
  by_cases em : P=[]
  · subst P; simp [total]
  by_cases z : M=0
  · have := total_le P cost 0 (by intro p h;simpa [z] using per _ h)
    rw [show total P cost=0 by omega];simp
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ em
  have w : b ≤ F.length*M := by
    have := Nat.le_trans (high _ hp) (Abel.cntCap F (passes p))
    exact Nat.le_trans (by omega : b ≤ F.length) (Nat.le_mul_of_pos_right _ (by omega))
  let U := F.length*M/b+1
  have bound (p) (m:p∈P) : cost p≤U^2 := by
    have t := Nat.div_mul_le_self (F.length*M) b
    have r := Nat.mod_add_div (F.length*M) b
    have q := Nat.mod_lt (F.length*M) bp
    have i : F.length*M < b*U := by unfold U;rw [Nat.mul_add,Nat.mul_one];omega
    have z := Nat.lt_of_le_of_lt (upper _ m) (Nat.pow_lt_pow_left i (by decide : 2≠0))
    rw [Nat.mul_pow] at z
    have := Nat.lt_of_mul_lt_mul_left z
    omega
  have z := split_price cost np nf bp high bound per (U+1) (by omega)
  have t : b*U≤2*(F.length*M) := by
    have := Nat.mul_div_le (F.length*M) b
    unfold U;rw [Nat.mul_add,Nat.mul_one];omega
  refine Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans z ?_)
  unfold purse
  have q := Nat.mul_le_mul_left (60*F.length*M) t
  grind

end
end Array101.Rail
#print axioms Array101.Rail.cheap