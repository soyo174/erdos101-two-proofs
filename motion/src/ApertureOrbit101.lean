import ApertureTide101
/- End cost and exact crossing toll. No spacing hypotheses in physical coordinates. -/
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

def Slot (j : Quad V→V) := ∀e,attends e (j e)

def slope (r : Sheet V K B D) := fun e=>(r.Z e).1

def gap (r : Sheet V K B D) (e f : Quad V) :=
  Radar.dist r.s r.x r.y r.Z e f

def pos (r : Sheet V K B D) (j:Quad V→V) (e:Quad V) :=
  Radar.slot r.s r.x r.y r.Z (j e) e

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Slot.clear (p : Slot j) (r : Sheet V K B D) : Clear r.W j (slope r) := by
  refine ⟨r.all.arena.graph.nd.sublist r.all.sub,?_⟩
  intro e m f n w q
  exact equal_gradient r.all.arena.graph r.all.arena.shines
    (r.all.sub.subset m) (r.all.sub.subset n) (p e) (w.symm ▸ p f) q

def shift (r : Sheet V K B D) (p : Slot j) (k : Nat) :=
  turn (p.clear r) k

theorem travel (r : Sheet V K B D) (p : Slot j) (k:Nat) (m : e∈r.W) :
    gap r e (shift r p k e)+pos r j e ≤
      pos r j (shift r p k e)+4+2*r.s.length*tick (wraps r.W j (slope r) k e) := by
  obtain ⟨b,u,d⟩ := turns (p.clear r) k m
  unfold shift
  unfold tick
  split
  · have g : gap r e (turn (p.clear r) k e) ≤ r.s.length :=
      List.Sublist.length_le List.filter_sublist
    have t : pos r j e ≤ r.s.length := Radar.slot_bound _ _ _ _ _ _
    omega
  rename_i ne
  have ord := (regular (p.clear r) m ne).2
  have ge : attends (turn (p.clear r) k e) (j e) := u ▸ p _
  have w := Radar.slot_near r.all.arena.graph r.all.thin r.all.arena.shines
    r.all.arena.gap (r.all.sub.subset m) (r.all.sub.subset b) (p e) ge ord
  unfold pos;rw [u,Nat.mul_zero,Nat.add_zero]
  exact w

omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale (l : List I) (g:I→Nat) (k:Nat) :
    mass l (fun i=>k*g i)=k*mass l g := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [CapAD101.mass_cons,Nat.mul_add,ih]

omit [OrderedRing K] in
theorem tails (r : Sheet V K B D) (p : Slot j) (k:Nat) :
    mass r.W (fun e=>tick (wraps r.W j (slope r) k e)) ≤ r.s.length*k :=
  wraps_count (p.clear r) k (fun _ h=>incident_mem r.all.arena.graph
    (r.all.sub.subset h) (p _))

theorem distance (r : Sheet V K B D) (p : Slot j) (k:Nat) :
    mass r.W (fun e=>gap r e (shift r p k e)) ≤ (4+8*D*k)*r.W.length := by
  have cost := mass_mono (fun e (m:e∈r.W)=>travel r p k m)
  simp only [Harvest.msum,scale,mass_const,shift,stationary] at cost
  have toll := Nat.mul_le_mul_left (2*r.s.length) (tails r p k)
  have h := Nat.mul_le_mul_left (2*k) r.all.dense
  rw [show 2*r.s.length*(r.s.length*k)=2*k*(r.s.length*r.s.length) by grind] at toll
  rw [show 2*k*(4*D*r.W.length)=8*D*k*r.W.length by grind] at h
  unfold shift
  rw [Nat.add_mul,Nat.mul_comm 4]
  omega

theorem tail_bound (r : Sheet V K B D) (p : Slot j) (k n:Nat) :
    n*(part r.W (fun e=>n≤gap r e (shift r p k e))).length ≤
      (4+8*D*k)*r.W.length := by
  rw [← Harvest.mtick,← scale]
  refine Nat.le_trans (mass_mono ?_) (distance r p k)
  intro e _
  unfold tick
  split <;> omega

end
end Aperture101.Meridian
