import ApertureFlow101
/- Removing the circular cut: exact O_k(n) first and last marks within word-radius k. -/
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

def address (r : Sheet V K B D) (q:Role) := index r.W (name q) (slope r)

def border (r : Sheet V K B D) (c:Key) (e:Quad V) :=
  wraps r.W (name c.1) (slope r) 1 (if c.2 then e else back r (chosen c.1) 1 e)

def last (r : Sheet V K B D) (e:Quad V) := ∃c,border r c e

def brink (r : Sheet V K B D) : Nat→Quad V→Prop
  | 0=>last r
  | n+1=>fun e=>last r e ∨ regress r (brink r n) e

def slip : Nat→Nat
  | 0=>8
  | n+1=>8+8*slip n

omit [OrderedRing K] in
theorem endcount (r : Sheet V K B D) (c:Key) :
    mass r.W (fun e=>tick (border r c e))≤r.s.length := by
  have d := tails r (chosen c.1) 1
  rw [Nat.mul_one] at d
  unfold border
  cases c.2
  · exact Nat.le_trans (Nat.le_of_eq (station r (chosen c.1) 1
      (fun e=>tick (wraps r.W (name c.1) (slope r) 1 e)))) d
  exact d

omit [OrderedRing K] in
theorem limcount (r : Sheet V K B D) :
    (part r.W (last r)).length≤8*r.s.length := by
  have h : (part r.W (last r)).length ≤
      mass r.W (fun e=>mass keys (fun c=>tick (border r c e))) := by
    rw [←Harvest.mtick]
    apply mass_mono
    intro e _
    rw [Harvest.mtick]
    unfold tick;split
    · rename_i d
      obtain ⟨c,a⟩ := d
      exact List.length_pos_of_mem (mem.mpr ⟨all_keys c,a⟩ :
        c∈part keys (fun f=>border r f e))
    exact Nat.zero_le _
  rw [Harvest.flip] at h
  rw [show 8=keys.length from rfl,←mass_const]
  exact Nat.le_trans h (mass_mono (fun c _=>endcount r c))

omit [OrderedRing K] in
theorem ends_rare (r : Sheet V K B D) (n:Nat) :
    (part r.W (brink r n)).length≤slip n*r.s.length := by
  induction n with
  | zero => exact limcount r
  | succ n ih =>
    have b := Radar.count_union (p:=brink r (n+1)) (q:=last r)
      (w:=regress r (brink r n)) r.W (fun _ _ h=>h)
    rw [slip,Nat.add_mul,Nat.mul_assoc]
    exact Nat.le_trans b (Nat.add_le_add (limcount _)
      (Nat.le_trans (branches _ _) (Nat.mul_le_mul_left _ ih)))

omit [OrderedRing K] in
theorem interior (m:e∈r.W) (h:¬ last r e) (q:Role) :
    address r q (move r (q,true) 1 e)=address r q e+1 ∧
    address r q (move r (q,false) 1 e)+1=address r q e := by
  have a := (chosen (V:=V) q).clear r
  have d : ¬wraps r.W (name q) (slope r) 1 e := fun w=>h ⟨(q,true),w⟩
  have b : ¬wraps r.W (name q) (slope r) 1 (back r (chosen q) 1 e) :=
    fun w=>h ⟨(q,false),w⟩
  obtain ⟨p,v⟩ := backward r (chosen q) 1 m
  exact ⟨(regular a m d).1, (regular a p b).1.symm.trans (congrArg (address r q) v)⟩

omit [OrderedRing K] in
theorem last_near (w:List Key) (p:w.length≤n) (h:¬brink r n e) :
    ¬last r (act r w e) := by
  induction w generalizing n e with
  | nil =>
    cases n with
    | zero => exact h
    | succ => exact fun u=>h (.inl u)
  | cons c w ih =>
    cases n with
    | zero => simp at p
    | succ n => exact ih (Nat.le_of_succ_le_succ p) (fun d=>h (.inr ⟨c,d⟩))

end
end Aperture101.Meridian
