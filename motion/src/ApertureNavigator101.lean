import ApertureStream101
/- Unwrapped ranks on every fixed walk and all its fixed pencil successors. -/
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
variable {p : Nat} {A:Ultra} {R:Nat→Sheet V K B D} {z:Nat→Quad V}
    {P: Nat→Quad V→Prop} {T: Nat→Nat→Quad V→Prop}


def trail (w:List Key) (q:Role) (k:Nat) := w++List.replicate k (q,true)

omit [OrderedRing K] in
theorem chain (r:Sheet V K B D) (u w:List Key) (e:Quad V) :
    act r (u++w) e=act r w (act r u e) := by
  induction u generalizing e with
  | nil=>rfl
  | cons c u ih=>exact ih _

omit [OrderedRing K] in
theorem trail_eq (w:List Key) (q:Role) (k:Nat) (m:e∈r.W) :
    act r (trail w q k) e=shift r (chosen q) k (act r w e) := by
  rw [trail,chain,repeated r (still w m)]
  rfl

omit [OrderedRing K] in
theorem trail_role (w:List Key) (q:Role) (k:Nat) (m:e∈r.W) :
    name q (act r (trail w q k) e)=name q (act r w e) := by
  rw [trail_eq _ _ _ m]
  exact (turns ((chosen q).clear r) k (still w m)).2.1

omit [OrderedRing K] in
theorem Pass.move_rank (h:Pass A R P T p z) (w:List Key) (q:Role) (k:Nat) :
    A.p (fun n=>address (R n) q (path R z (trail w q k) n) =
        address (R n) q (path R z w n)+k) := by
  induction k with
  | zero =>
    apply A.all
    intro n
    simp [trail]
  | succ k ih =>
    apply A.more (A.both (h.clear (trail w q k)) (A.both (h.live (trail w q k)) ih))
    intro n g
    have b := (interior g.2.1 g.1 q).1
    have step : trail w q (k+1)=trail w q k++[(q,true)] := by
      simp [trail,List.replicate_succ']
    rw [step]
    unfold path at *
    rw [chain]
    exact b.trans (congrArg (·+1) g.2.2)

omit [OrderedRing K] in
theorem Pass.coherent (h:Pass A R P T p z) (w:List Key) (q:Role) (k:Nat) :
    A.p (fun n=>path R z (trail w q k) n ∈ (R n).W ∧
      name q (path R z (trail w q k) n)=name q (path R z w n) ∧
      address (R n) q (path R z (trail w q k) n) = address (R n) q (path R z w n)+k) :=
  A.more (A.both h.active (h.move_rank w q k))
    (fun _ g=>⟨still _ g.1,trail_role _ _ _ g.1,g.2⟩)


def tailErr (r : Sheet V K B D) (q:Role) (k:Nat) (e:Quad V) :=
  wraps r.W (name q) (slope r) k e ∨
    wraps r.W (name q) (slope r) k (back r (chosen q) k e)

omit [OrderedRing K] in
theorem cut_size (r:Sheet V K B D) (q:Role) (k:Nat) :
    (part r.W (tailErr r q k)).length ≤ 2*(r.s.length*k) := by
  let p := wraps r.W (name q) (slope r) k
  have a := Radar.count_union (p:=tailErr r q k) (q:=p) (w:=fun e=>p (back r (chosen q) k e))
    r.W (fun _ _ b=>b)
  rw [←Harvest.mtick,←Harvest.mtick,←Harvest.mtick] at a
  rw [station r (chosen q) k (fun e=>tick (p e))] at a
  have b : mass r.W (fun e=>tick (p e)) ≤ r.s.length*k := tails r (chosen q) k
  rw [←Harvest.mtick]
  omega

omit [OrderedRing K] in
theorem wrap_debit (r : Sheet V K B D) (k:Nat) :
    (part r.W (fun e=>tailErr r .A k e ∨ tailErr r .B k e)).length ≤
      4*(r.s.length*k) := by
  refine Nat.le_trans (Radar.count_union (q:=tailErr r .A k) (w:=tailErr r .B k)
    _ (fun _ _ a=>a)) ?_
  have a := cut_size r .A k
  have b := cut_size r .B k
  omega

end
end Aperture101.Meridian
