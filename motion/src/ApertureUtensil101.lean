import ApertureTrack101
/- A genuine common field on each bounded-distance component; it contains every bounded angular datum. -/
namespace Aperture101.Germ
open Lean.Grind Classical Trace Drift
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1400000
variable {K E I : Type} [Field K] [Field E] {P Q : Nat→Prop}


open CapAD101 (Quad)
open CapVal101 CapViewAD101 Variation
variable {A : Ultra} {V : Type} {s F : List V} {t : List (Quad V)}
    {x y : Nat→V→K} {Z : Nat→Quad V→K×K}


variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    {B D m k : Nat} {S : K→Prop}

variable {r : Nat→Sheet V K B D} {z f : Nat→Quad V}

theorem join (l : Ready r) (a : Active A r z) {x y : Cloud A K}
    (h : fieldOf A S r z x) (g : fieldOf A S r z y) :
    ∃k,4≤k ∧ pool A S r z k x ∧ pool A S r z k y := by
  obtain ⟨k,m,n⟩ := h
  obtain ⟨j,i,p⟩ := g
  let b := 4+Horizon.roof B D*k
  let c := 4+Horizon.roof B D*j
  exact ⟨b+c,by unfold b;omega,outer l a m (Nat.le_add_right b c) n,
    outer l a i (Nat.le_add_left c b) p⟩

theorem all_field (l : Ready r) (a : Active A r z) :
    Base (fieldOf A S r z) := by
  have unit (k:Nat) : Base (pool A S r z k) := Scope.base _ _ _
  refine ⟨⟨4,Nat.le_refl _,(unit _).zero⟩,⟨4,Nat.le_refl _,(unit _).one⟩,?_,?_,?_⟩
  · intro x y h g
    obtain ⟨k,m,n,p⟩ := join l a h g
    exact ⟨k,m,(unit k).sub n p⟩
  · intro x y h g
    obtain ⟨k,m,n,p⟩ := join l a h g
    exact ⟨k,m,(unit k).mul n p⟩
  rintro x ⟨k,m,n⟩ nz
  exact ⟨k,m,(unit k).inv n nz⟩

theorem residue_field (l : Ready r) (a : Active A r z) :
    Base (visible A S r z) := by
  let R := reduction A K
  have u : Base (fieldOf A S r z) := all_field l a
  refine ⟨⟨0,u.zero,R.zero⟩,⟨1,u.one,R.one⟩,?_,?_,?_⟩
  · rintro x y ⟨i,m,h⟩ ⟨j,n,p⟩
    exact ⟨i-j,u.sub m n,R.sub h p⟩
  · rintro x y ⟨i,m,h⟩ ⟨j,n,p⟩
    exact ⟨i*j,u.mul m n,R.mul h p⟩
  rintro x ⟨i,m,h⟩ nz
  have n : i≠0 := by
    rintro rfl
    exact nz (R.uni h R.zero)
  exact ⟨i⁻¹,u.inv m n,R.inv h nz⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem here (l : Ready r) (a : Active A r z) {i : Nat→V}
    (h : A.p (fun n=>attends (z n) (i n))) :
    fieldOf A S r z (mk A (fun n=>(r n).x (i n))) ∧
    fieldOf A S r z (mk A (fun n=>(r n).y (i n))) ∧
    fieldOf A S r z (mk A (fun n=>((r n).Z (z n)).1)) ∧
    fieldOf A S r z (mk A (fun n=>((r n).Z (z n)).2)) := by
  let k := 4
  have g := A.both (ongoing l a (Nat.le_refl k)) h
  have mem : A.p (fun n=>(r n).x (i n)∈coords (r n) (z n) k ∧
      (r n).y (i n)∈coords (r n) (z n) k ∧ ((r n).Z (z n)).1∈coords (r n) (z n) k ∧
      ((r n).Z (z n)).2∈coords (r n) (z n) k) := by
    apply A.more g
    intro n v
    obtain ⟨⟨_,_,_,p,_⟩,e,_⟩ := (r n).all.rich (z n) k v.1
    have b := incident_mem p e v.2
    have w := (Horizon.listed (s:=(r n).u (z n) k) (t:=(r n).F (z n) k)
      (x:=(r n).x) (y:=(r n).y) (Z:=(r n).Z)
      (P:=fun v=>v∈coords (r n) (z n) k)).mp (fun _ z=>z)
    exact ⟨(w.1 _ b).1,(w.1 _ b).2,w.2 _ e⟩
  exact ⟨⟨k,Nat.le_refl _,Scope.used S (A.more mem (fun _ p=>p.1))⟩,
      ⟨k,Nat.le_refl _,Scope.used S (A.more mem (fun _ p=>p.2.1))⟩,
      ⟨k,Nat.le_refl _,Scope.used S (A.more mem (fun _ p=>p.2.2.1))⟩,
      ⟨k,Nat.le_refl _,Scope.used S (A.more mem (fun _ p=>p.2.2.2))⟩⟩

theorem angles (cp : Supremum K) (l : Ready r) (a : Active A r z)
    (b : Active A r f) (c : Close A r z f) {i : Nat→V}
    (h : A.p (fun n=>attends (f n) (i n))) :
    ∃w:K,visible A S r z w ∧ Follows A (fun n=>(r n).x (i n)) w := by
  have tiny : A.p (fun n=>Box (B:K) ((r n).x (i n))) := by
    apply A.more (A.both b h)
    exact fun n g=>(r n).all.arena.box _ (incident_mem (r n).all.arena.graph
      ((r n).all.sub.subset g.1) g.2)
  obtain ⟨w,m⟩ := bounded cp tiny
  exact ⟨w,⟨_,reroot l a b c (here l b h).1,_,rfl,m⟩,m⟩



omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem many (A : Ultra) (l : Ready r) : ∃z,Active A r z := by
  have p (n:Nat) : ∃e,e∈(r n).W := by
    apply List.exists_mem_of_ne_nil
    intro eq
    have d := (r n).all.dense
    have x := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos n) (l n))
      (Nat.lt_of_lt_of_le (Nat.succ_pos n) (l n))
    rw [eq,List.length_nil,Nat.mul_zero] at d
    omega
  obtain ⟨w,q⟩ := Classical.axiomOfChoice p
  exact ⟨w,A.all q⟩

omit [Field E] in
theorem from_inputs (cp : Supremum K) (h : Net.Inputs V E K) :
    ∃D B:Nat,0<D ∧ 0<B ∧ ∃r:Nat→Sheet V K B D,Ready r ∧
      ∀A:Ultra,(∃z,Active A r z) ∧
      ∀z,Active A r z→∀S:K→Prop,Base S→
        Base (visible A S r z) ∧ Controls S (visible A S r z) (8192*Horizon.limitSize B D) ∧
        ∀ f,Active A r f→Close A r z f→
          visible A S r z=visible A S r f ∧
          ∀i:Nat→V,A.p (fun n=>attends (f n) (i n))→
            ∃w:K,visible A S r z w ∧ Follows A (fun n=>(r n).x (i n)) w := by
  obtain ⟨d,b,hd,hb,r,l⟩ := sequence cp h
  exact ⟨d,b,hd,hb,r,l,fun A=>⟨many A l,fun _ a _ g=>⟨residue_field l a,
    resolved l a g,fun _ b c=>⟨unchanged l a b c,fun _ h=>angles cp l a b c h⟩⟩⟩⟩


end
end Aperture101.Germ
