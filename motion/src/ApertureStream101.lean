import ApertureEvents101
/- A countable collection of tests is imposed on the original germ, with no subsequence changes. -/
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

private theorem deep (fallback : I) (Q : Nat→I→Prop) (n:Nat) :
    ∃y:I,∀m≤n,(∃x,Q m x)→∃k,m≤k∧Q k y := by
  induction n with
  | zero =>
    by_cases h:∃x,Q 0 x
    · obtain ⟨x,m⟩ := h
      exact ⟨x,fun _ l _=>⟨0,l,m⟩⟩
    exact ⟨fallback,fun m u v=>False.elim (h ((show m=0 by omega) ▸ v))⟩
  | succ n ih =>
    by_cases h:∃x,Q (n+1) x
    · obtain ⟨x,m⟩ := h
      exact ⟨x,fun _ l _=>⟨n+1,l,m⟩⟩
    obtain ⟨y,p⟩ := ih
    refine ⟨y,fun m l v=>?_⟩
    by_cases b:m=n+1
    · exact False.elim (h (b ▸ v))
    exact p _ (by omega) v

theorem diagonal (fallback:I) (Q:Nat→Nat→I→Prop)
    (h:∀m,A.p (fun n=>∃e,Q n m e)) :
    ∃z:Nat→I,∀m,A.p (fun n=>∃k,m≤k ∧ Q n k (z n)) := by
  obtain ⟨z,b⟩ := Classical.axiomOfChoice (fun n=>deep fallback (Q n) n)
  exact ⟨z,fun m=>A.more (A.both (A.tails (P:=fun n=>m≤n) ⟨m,fun _ e=>e⟩)
    (h m)) (fun n e=>b n m e.1 e.2)⟩

def Pass (A:Ultra) (R:Nat→Sheet V K B D) (P:Nat→Quad V→Prop)
    (T:Nat→Nat→Quad V→Prop) (p:Nat) (z:Nat→Quad V) :=
  ∀m,A.p (fun n=>∃k,m≤k ∧ z n∈(R n).W ∧ pleasant (R n) (P n) (T n) p k (z n))

theorem stream (l : Ready R) (p:Nat)
    (P:Nat→Quad V→Prop) (T:Nat→Nat→Quad V→Prop)
    (few : A.p (fun n=>(R n).W.length≤p*(part (R n).W (P n)).length))
    (tests : ∀j,A.p (fun n=>quota p j*(part (R n).W (T n j)).length≤(R n).W.length)) :
    ∃z,Pass A R P T p z := by
  obtain ⟨z,_⟩ := many A l
  apply diagonal (z 0) (fun n k e=>e∈(R n).W ∧ pleasant (R n) (P n) (T n) p k e)
  intro m
  have a := A.every (List.range m) (fun n j=>
      quota p j*(part (R n).W (T n j)).length≤(R n).W.length) (fun j _=>tests j)
  have b := A.tails (P:=fun n=>8*p*slip m*(4*D)≤n) ⟨_,fun _ e=>e⟩
  apply A.more (A.both few (A.both a b))
  intro n u
  have dn : 0<(R n).s.length:=Nat.lt_of_lt_of_le (Nat.succ_pos n) (l n)
  have big := Nat.le_trans u.2.2 (Nat.le_trans (Nat.le_succ _) (l n))
  have x := safe_count (R n) (P n) (T n) p m u.1
    (fun j d=>u.2.1 j (List.mem_range.mpr d)) big dn
  have positive : 0<(R n).W.length :=
    Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos dn dn) (R n).all.dense)
  obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le positive x)))
  exact ⟨e,mem.mp h⟩


def path (R:Nat→Sheet V K B D) (z:Nat→Quad V) (w:List Key) :=
  fun n=>act (R n) w (z n)

omit [OrderedRing K] in
theorem Pass.active (h:Pass A R P T p z) : Active A R z :=
  A.more (h 0) (by rintro n ⟨_,_,b,_⟩;exact b)

omit [OrderedRing K] in
theorem Pass.live (h:Pass A R P T p z) (w:List Key) : Active A R (path R z w) :=
  A.more h.active (fun _ m=>still w m)

omit [OrderedRing K] in
theorem Pass.retain (h:Pass A R P T p z) : A.p (fun n=>P n (z n)) :=
  A.more (h 0) (by rintro n ⟨_,_,_,b,_⟩;exact b)

theorem Pass.close (h:Pass A R P T p z) (w:List Key) : Close A R z (path R z w) :=
  ⟨cost (budget D (2*p)) w, A.more (h 0) (by
    rintro n ⟨_,_,m,_,s,_⟩
    exact s.along m w)⟩

omit [OrderedRing K] in
theorem Pass.clear (h:Pass A R P T p z) (w:List Key) :
    A.p (fun n=>¬last (R n) (path R z w n)) :=
  A.more (h w.length) (by
    rintro n ⟨_,len,_,_,_,b,_⟩
    exact last_near w len b)

omit [OrderedRing K] in
theorem Pass.avoid (h:Pass A R P T p z) (w:List Key) (len:w.length≤k) :
    A.p (fun n=>¬T n k (path R z w n)) :=
  A.more (h (k+1)) (by
    rintro n ⟨_,b,_,_,_,_,q⟩
    exact fan_near w len (fun g=>q ⟨k,b,g⟩))

end
end Aperture101.Meridian
