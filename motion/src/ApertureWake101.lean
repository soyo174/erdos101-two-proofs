import ApertureMaximal101
/- Uniform all-rank bound on both ascending and descending star shifts. -/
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

variable {p : Slot j} {H : Nat}

def back (r : Sheet V K B D) (p : Slot j) (k:Nat) (e:Quad V) :=
  if h:∃f∈r.W,shift r p k f=e then choose h else e

omit [OrderedRing K] in
theorem backward (r : Sheet V K B D) (p : Slot j) (k:Nat) (m:e∈r.W) :
    back r p k e∈r.W ∧ shift r p k (back r p k e)=e := by
  have h : ∃f∈r.W,shift r p k f=e := List.mem_map.mp ((full_turn (p.clear r) k).mem_iff.mpr m)
  rw [back,dif_pos h]
  exact choose_spec h

omit [OrderedRing K] in
theorem right_inv (r : Sheet V K B D) (p : Slot j) (k:Nat) (m:e∈r.W) :
    back r p k (shift r p k e)=e := by
  obtain ⟨n,q⟩ := backward r p k (turns (p.clear r) k m).1
  exact turn_unique (p.clear r) n m q

theorem mass_congr {X:Type} (s : List X) {f g : X→Nat} (q:∀i∈s,f i=g i) :
    mass s f=mass s g := by
  unfold mass;rw [List.map_congr_left q]

omit [OrderedRing K] in
theorem station (r : Sheet V K B D) (p : Slot j) (k:Nat) (f:Quad V→Nat) :
    mass r.W (fun i=>f (back r p k i))=mass r.W f := by
  rw [←stationary (p.clear r) k (fun i=>f (back r p k i))]
  exact mass_congr _ (fun _ h=>congrArg f (right_inv r p k h))

theorem back_dist (r : Sheet V K B D) (p : Slot j) (k:Nat) :
    mass r.W (fun e=>gap r e (back r p k e))≤(4+8*D*k)*r.W.length := by
  rw [←stationary (p.clear r) k]
  refine Nat.le_trans ?_ (distance r p k)
  apply mass_mono
  intro e m
  change gap r (shift r p k e) (back r p k (shift r p k e)) ≤ _
  rw [right_inv r p k m]
  exact Nat.le_of_eq (Radar.flip _ _ _ _ _ _)

omit [OrderedRing K] in
theorem advance (m:e∈r.W) (k:Nat) :
    shift r p k (shift r p 1 e)=shift r p (k+1) e := by
  rw [Nat.add_comm k]
  exact turn_group (p.clear r) m 1 k

omit [OrderedRing K] in
theorem retreat (m:e∈r.W) (k:Nat) :
    back r p k (back r p 1 e)=back r p (k+1) e := by
  obtain ⟨a,b⟩ := backward r p 1 m
  obtain ⟨c,d⟩ := backward r p k a
  obtain ⟨v,w⟩ := backward r p (k+1) m
  apply turn_unique (p.clear r) (k:=k+1) c v
  unfold shift at b d w
  rw [←turn_group (p.clear r) c k 1,d,b,w]


theorem long_bill (r : Sheet V K B D) (g:Nat→Quad V→Quad V)
    (unit : ∀e∈r.W,g 0 e=e)
    (next : ∀e∈r.W,g 1 e∈r.W)
    (add : ∀e∈r.W,∀k,g k (g 1 e)=g (k+1) e)
    (n:Nat) (m:e∈r.W) :
    gap r e (g n e) ≤ bills (g 1) (fun f=>gap r f (g 1 f)) n e + 4 := by
  induction n generalizing e with
  | zero =>
    rw [unit _ m,bills]
    exact Horizon.close_self r.all.arena.graph r.all.thin r.all.arena.shines
      r.all.arena.gap (r.all.sub.subset m)
  | succ n ih =>
    rw [← add _ m n,bills,Nat.add_assoc]
    exact Nat.le_trans (Radar.triangle _ _ _ _ _ _ (g 1 e))
      (Nat.add_le_add_left (ih (next e m)) _)

theorem drift (r : Sheet V K B D) (g:Nat→Quad V→Quad V)
    (unit : ∀e∈r.W,g 0 e=e)
    (next : ∀e∈r.W,g 1 e∈r.W)
    (add : ∀e∈r.W,∀k,g k (g 1 e)=g (k+1) e)
    (st : ∀f:Quad V→Nat,mass r.W (fun i=>f (g 1 i))=mass r.W f)
    (d : mass r.W (fun i=>gap r i (g 1 i))≤(4+8*D)*r.W.length)
    (H:Nat) :
    H*(part r.W (fun e=>∃k,k*H+4<gap r e (g k e))).length ≤ (4+8*D)*r.W.length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_)
    (Nat.le_trans (maximal_all st H (fun i=>gap r i (g 1 i))) d)
  apply (cell (r.all.arena.graph.nd.sublist r.all.sub)).length_le_of_subset
  intro e he
  obtain ⟨m,k,h⟩ := mem.mp he
  have := long_bill r g unit next add k m
  exact mem.mpr ⟨m,k,by omega⟩

theorem ahead (r : Sheet V K B D) (p : Slot j) (H:Nat) :
    H*(part r.W (fun e=>∃k,k*H+4<gap r e (shift r p k e))).length ≤ (4+8*D)*r.W.length :=
  drift r (shift r p) (fun _ m=>turn_id _ m) (fun _ m=>(turns _ _ m).1)
    (fun _ m=>advance m) (stationary (p.clear r) 1)
    (by simpa only [Nat.mul_one] using distance r p 1) H

theorem behind (r : Sheet V K B D) (p : Slot j) (H:Nat) :
    H*(part r.W (fun e=>∃k,k*H+4<gap r e (back r p k e))).length ≤ (4+8*D)*r.W.length := by
  refine drift r (back r p) ?_ (fun _ m=>(backward r p 1 m).1)
    (fun _ m=>retreat m) (station r p 1)
    (by simpa only [Nat.mul_one] using back_dist r p 1) H
  intro e m
  obtain ⟨v,b⟩ := backward r p 0 m
  exact (turn_id (p.clear r) v).symm.trans b

end
end Aperture101.Meridian
