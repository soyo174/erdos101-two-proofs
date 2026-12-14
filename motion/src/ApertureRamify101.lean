import ApertureWake101
/- Simultaneous shifts of the four roles in both directions. -/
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

inductive Role where
  | A | B | C | D

def name : Role→Quad V→V
  | .A=>Quad.a
  | .B=>Quad.b
  | .C=>Quad.c
  | .D=>Quad.d

theorem chosen (q:Role) : Slot (V:=V) (name q) := by
  intro e
  cases q <;> simp [attends,name]

abbrev Key := Role×Bool

def keys : List Key :=
  [(.A,true),(.A,false),(.B,true),(.B,false),(.C,true),(.C,false),(.D,true),(.D,false)]

theorem all_keys (c:Key) : c∈keys := by
  obtain ⟨q,b⟩ := c
  cases q <;> cases b <;> simp [keys]

def move (r : Sheet V K B D) (c:Key) :=
  if c.2 then shift r (chosen c.1) else back r (chosen c.1)

omit [OrderedRing K] in
theorem keep (r : Sheet V K B D) (c:Key) (k:Nat) (m:e∈r.W) :
    move r c k e∈r.W := by
  unfold move
  split
  · exact (turns _ _ m).1
  exact (backward _ _ _ m).1

omit [OrderedRing K] in
theorem stat (r : Sheet V K B D) (c:Key) (k:Nat) (f:Quad V→Nat) :
    mass r.W (fun i=>f (move r c k i))=mass r.W f := by
  unfold move;split
  · exact stationary _ _ _
  exact station _ _ _ _

def failed (r : Sheet V K B D) (H:Nat) (e:Quad V) :=
  ∃c k, k*H+4 < gap r e (move r c k e)

theorem failures (r : Sheet V K B D) (H:Nat) :
    H*(part r.W (failed r H)).length ≤ 8*((4+8*D)*r.W.length) := by
  let bad := fun e c=>∃k, k*H+4 < gap r e (move r c k e)
  have one (c:Key) : H*(part r.W (fun e=>bad e c)).length≤(4+8*D)*r.W.length := by
    unfold bad move
    cases c.2
    · exact behind r (chosen c.1) H
    exact ahead r (chosen c.1) H
  have h : (part r.W (failed r H)).length ≤
      mass r.W (fun e=>mass keys (fun c=>tick (bad e c))) := by
    rw [←Harvest.mtick]
    apply mass_mono
    intro e _
    rw [Harvest.mtick]
    unfold tick;split
    · rename_i d
      obtain ⟨c,k,a⟩ := d
      exact List.length_pos_of_mem (mem.mpr ⟨all_keys c,k,a⟩ :
        c∈part keys (bad e))
    exact Nat.zero_le _
  rw [Harvest.flip] at h
  refine Nat.le_trans (Nat.mul_le_mul_left H h) ?_
  rw [←scale,show 8=keys.length from rfl,←mass_const]
  apply mass_mono
  intro c _
  rw [Harvest.mtick]
  exact one c

def regress (r : Sheet V K B D) (P : Quad V→Prop) (e:Quad V) :=
  ∃c,P (move r c 1 e)

omit [OrderedRing K] in
theorem branches (r : Sheet V K B D) (P : Quad V→Prop) :
    (part r.W (regress r P)).length ≤ 8*(part r.W P).length := by
  have h : (part r.W (regress r P)).length ≤
      mass r.W (fun e=>mass keys (fun c=>tick (P (move r c 1 e)))) := by
    rw [←Harvest.mtick]
    apply mass_mono
    intro e _
    rw [Harvest.mtick]
    unfold tick;split
    · rename_i d
      obtain ⟨c,a⟩ := d
      exact List.length_pos_of_mem (mem.mpr ⟨all_keys c,a⟩ :
        c∈part keys (fun f=>P (move r f 1 e)))
    exact Nat.zero_le _
  rw [Harvest.flip] at h
  rw [show 8=keys.length from rfl,←mass_const]
  refine Nat.le_trans h (mass_mono ?_)
  intro c _
  rw [stat r c 1 (fun i=>tick (P i)),Harvest.mtick]
  exact Nat.le_refl _


def lost (r : Sheet V K B D) : Nat→Nat→Quad V→Prop
  | 0,H => failed r H
  | n+1,H => fun e=>failed r H e ∨ regress r (lost r n (16*H)) e

theorem loss (r : Sheet V K B D) (n H:Nat) :
    H*(part r.W (lost r n H)).length ≤ 16*((4+8*D)*r.W.length) := by
  induction n generalizing H with
  | zero => rw [lost];have := failures r H;omega
  | succ n ih =>
    have a := Radar.count_union (p:=lost r (n+1) H) (q:=failed r H)
      (w:=regress r (lost r n (16*H))) r.W (fun _ _ h=>h)
    have b := Nat.mul_le_mul_left H (Nat.le_trans a (Nat.add_le_add_left (branches _ _) _))
    rw [Nat.mul_add, Nat.mul_left_comm H 8] at b
    have c := ih (16*H)
    rw [Nat.mul_assoc] at c
    have d := failures r H
    omega

def Stable (r : Sheet V K B D) (H:Nat) (e:Quad V) :=
  ∀n,¬lost r n H e

omit [OrderedRing K] in
theorem nested_lost (r : Sheet V K B D) (H n:Nat) (e:Quad V)
    (d:lost r n H e) : lost r (n+1) H e := by
  induction n generalizing H e with
  | zero => exact .inl d
  | succ n ih =>
    rcases d with a|⟨c,x⟩
    · exact .inl a
    exact .inr ⟨c,ih _ _ x⟩

theorem unsafe_bound (r : Sheet V K B D) (H:Nat) :
    H*(part r.W (fun e=>¬ Stable r H e)).length ≤ 16*((4+8*D)*r.W.length) := by
  obtain ⟨n,g⟩ := last_time (f:=fun e k=>lost r k H e) r.W
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (loss r n H)
  apply (cell (r.all.arena.graph.nd.sublist r.all.sub)).length_le_of_subset
  intro i hi
  obtain ⟨m,b⟩ := mem.mp hi
  obtain ⟨k,q,d⟩ := g i m (Classical.byContradiction (fun h=>b (fun k e=>h ⟨k,e⟩)))
  refine mem.mpr ⟨m,?_⟩
  clear g
  induction q with
  | refl => exact d
  | step _ ih => exact nested_lost r H _ _ ih

end
end Aperture101.Meridian
