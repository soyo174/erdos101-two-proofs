import ApertureOrbit101
/- Finite maximal inequality by exact telescoping, without probability or convergence. -/
namespace Aperture101.Meridian
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad tick mass mass_const mass_mono mass_perm)
open Net (part mem cell)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1300000
variable {K V I : Type} [LT K]
    {W : List I} {i : V} {j : I→V} {e f : I} {x : I→K} {k n : Nat}

variable {T : I→I} {w : I→Nat} {H m : Nat}

def credit (T : I→I) (w : I→Nat) (H : Nat) : Nat→I→Nat
  | 0,_=>0
  | n+1,e=>w e + credit T w H n (T e) - H

def bills (T : I→I) (w : I→Nat) : Nat→I→Nat
  | 0,_=>0
  | n+1,e=>w e + bills T w n (T e)

theorem accrue (n : Nat) (e : I) : credit T w H n e≤credit T w H (n+1) e := by
  induction n generalizing e with
  | zero => simp [credit]
  | succ n ih =>
    simp only [credit]
    exact Nat.sub_le_sub_right (Nat.add_le_add_left (ih _) _) _

theorem increase (e : I) (h:k≤n) : credit T w H k e≤credit T w H n e := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (accrue _ _)

theorem transfer (e : I) (n : Nat) :
    credit T w H n e + H*tick (0<credit T w H n e) ≤ w e+credit T w H n (T e) := by
  have a : credit T w H n e≤credit T w H (n+1) e := accrue _ _
  rw [credit] at a
  unfold tick
  split <;> omega

theorem funding (T : I→I) (w : I→Nat) (n : Nat) (e:I) :
    bills T w n e ≤ credit T w H n e + n*H := by
  induction n generalizing e with
  | zero => simp [bills,credit]
  | succ n ih =>
    have := ih (T e)
    rw [bills,credit,Nat.succ_mul];omega

theorem maximal (s : ∀f:I→Nat,mass W (fun i=>f (T i))=mass W f) (H n : Nat)
    (w : I→Nat) :
    H*(part W (fun e=>0<credit T w H n e)).length ≤ mass W w := by
  have a := mass_mono (s:=W) (fun i _=>transfer (H:=H) (T:=T) (w:=w) i n)
  rw [Harvest.msum,Harvest.msum,scale,s (credit T w H n), Harvest.mtick] at a
  omega

theorem debit {k n:Nat} (h:k≤n) (c : credit T w H n e=0) :
    bills T w k e≤k*H := by
  have p : credit T w H k e ≤ credit T w H n e := increase e h
  have := funding (H:=H) T w k e
  omega


theorem last_time {f : I→Nat→Prop} (l : List I) :
    ∃n,∀e∈l,(∃k,f e k)→∃k,k≤n ∧ f e k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons e l ih =>
    obtain ⟨n,g⟩ := ih
    by_cases v : ∃k,f e k
    · obtain ⟨k,d⟩ := v
      refine ⟨n+k,?_⟩
      intro i hi p
      rcases List.mem_cons.mp hi with rfl|h
      · exact ⟨k,by omega,d⟩
      obtain ⟨j,b,c⟩ := g _ h p
      exact ⟨j,by omega,c⟩
    refine ⟨n,?_⟩
    intro i hi p
    rcases List.mem_cons.mp hi with rfl|h
    · exact False.elim (v p)
    exact g _ h p

theorem maximal_all (s : ∀f:I→Nat,mass W (fun i=>f (T i))=mass W f)
    (H : Nat) (w : I→Nat) :
    H*(part W (fun e=>∃k,k*H<bills T w k e)).length ≤ mass W w := by
  obtain ⟨n,g⟩ := last_time (f:=fun e k=>k*H<bills T w k e) W
  refine Nat.le_trans (Nat.mul_le_mul_left H ?_) (maximal s H n w)
  rw [←Harvest.mtick,←Harvest.mtick]
  apply mass_mono
  intro e m
  unfold tick
  split
  · rename_i v
    obtain ⟨k,b,d⟩ := g e m v
    split
    · exact Nat.le_refl _
    rename_i bad
    exact False.elim ((Nat.not_le_of_lt d) (debit b (by omega)))
  exact Nat.zero_le _

end
end Aperture101.Meridian
