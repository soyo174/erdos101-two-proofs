import ApertureWarp101
/- A common four-role order with global separation. Only the first
three abscissae need to be placed in fixed bins: one could equally use
the last three. All constants are finite and fixed before the instance. -/
namespace Aperture101.Net
open Classical
noncomputable section
universe u v w
set_option maxHeartbeats 700000
variable {V : Type v} {E : Type w}

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
variable {F : Type u} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

variable {A : Nat} {x : V → F} {t : List E} {r : Row V E}

theorem bucket {x : F} (p : 0 ≤ x) (z : x ≤ (A:F)) :
    ∃ i : Nat, i ≤ A ∧ (i:F) ≤ x ∧ x ≤ (i:F) + 1 := by
  induction A with
  | zero =>
    rw [Semiring.natCast_zero] at z
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [Semiring.natCast_zero];grind
  | succ A ih =>
    by_cases low : x ≤ (A:F)
    · obtain ⟨i,a,b,c⟩ := ih low
      exact ⟨i,by omega,b,c⟩
    · rw [Semiring.natCast_add,Semiring.natCast_one] at z
      exact ⟨A,by omega,by grind,z⟩

theorem bins (tn : t.Nodup) {u : E → F}
    (cap : ∀ i ∈ t, Box (A:F) (u i)) :
    ∃ z : List E, z ⊆ t ∧ z.Nodup ∧ t.length ≤ (2*A+1)*z.length ∧
      ∀ i ∈ z, ∀ j ∈ z, u i ≤ u j + 1 := by
  let c := List.range (2*A+1)
  let P := fun (k : Nat) (e : E) => (k:F) ≤ u e + (A:F) ∧ u e + (A:F) ≤ (k:F)+1
  have a (e : E) : ∃ k, e ∈ t → k ∈ c ∧ P k e := by
    by_cases he : e ∈ t
    · have w := cap _ he
      unfold Box at w
      have p : 0 ≤ u e+(A:F) := by grind
      have q : u e+(A:F) ≤ ((2*A:Nat):F) := by grind
      obtain ⟨i,hi,b⟩ := bucket p q
      exact ⟨i,fun _ => ⟨List.mem_range.mpr (by omega),b⟩⟩
    · exact ⟨0,fun m => absurd m he⟩
  have len : t.length ≤ (pencils c t P).length := by
    exact fit (f:=fun e => ((a e).choose,e)) tn
      (fun e he => pencils_have ((a e).choose_spec he).1 he ((a e).choose_spec he).2)
      (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
  have eq : c.length = 2*A+1 := List.length_range
  obtain ⟨j,_,best⟩ := peak (s:=c) (by omega) (fun k => (part t (P k)).length)
  have d := Nat.le_trans len (pencils_bound best)
  rw [eq] at d
  refine ⟨part t (P j),sub _ _,cell tn,d,?_⟩
  intro i hi k hk
  have a := (mem.mp hi).2
  have b := (mem.mp hk).2
  unfold P at a b
  grind

def Tower (r : Row V E) (t : List E) (x : V → F) :=
  ∀ e ∈ t, x (r.A e)+2 ≤ x (r.B e) ∧ x (r.B e)+2 ≤ x (r.C e) ∧
    x (r.C e)+2 ≤ x (r.D e)

def fee (A : Nat) := (2*A+1)*(2*A+1)*(2*A+1)

theorem Tower.align (step : Tower r t x) (tn : t.Nodup)
    (cap : ∀ e ∈ t, Box (A:F) (x (r.A e)) ∧ Box (A:F) (x (r.B e)) ∧ Box (A:F) (x (r.C e))) :
    ∃ z : List E, z ⊆ t ∧ z.Nodup ∧ t.length ≤ fee A*z.length ∧ Gap r z x := by
  obtain ⟨l,lt',ln,lp,la⟩ := bins (u:=fun e => x (r.A e)) tn (fun _ e => (cap _ e).1)
  obtain ⟨m,ml,mn,mp,mb⟩ := bins (u:=fun e => x (r.B e)) ln (fun _ e => (cap _ (lt' e)).2.1)
  obtain ⟨z,zm,zn,zp,zc⟩ := bins (u:=fun e => x (r.C e)) mn (fun _ e => (cap _ (lt' (ml e))).2.2)
  refine ⟨z,fun _ e => lt' (ml (zm e)),zn,?_,?_⟩
  · unfold fee
    have r1 := Nat.mul_le_mul_left (2*A+1) mp
    have r2 := Nat.mul_le_mul_left ((2*A+1)*(2*A+1)) zp
    grind
  intro e he f hf
  have a := la e (ml (zm he)) f (ml (zm hf))
  have b := mb e (zm he) f (zm hf)
  have c := zc e he f hf
  have s := step f (lt' (ml (zm hf)))
  grind

def Sorted (x : V → F) (q : Quad V) :=
  x q.P+2 ≤ x q.Q ∧ x q.Q+2 ≤ x q.R ∧ x q.R+2 ≤ x q.U

theorem reassign {q : Quad V} (nd : q.list.Nodup)
    (dist : ∀ i ∈ q.list, ∀ j ∈ q.list, i ≠ j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i) :
    ∃ w : Quad V, w.list.Perm q.list ∧ Sorted x w := by
  let cmp := fun i j => decide (x i ≤ x j)
  have a : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    intro i j k
    simp only [cmp,decide_eq_true_eq]; grind
  have b : ∀ i j, (cmp i j || cmp j i) = true := by
    intro i j
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; grind
  have h := List.pairwise_mergeSort a b q.list
  have m := List.mergeSort_perm q.list cmp
  let z := q.list.mergeSort cmp
  have l : z.length = 4 := m.length_eq
  have n : z.Nodup := m.symm.nodup nd
  have perm : z.Perm q.list := m
  have o : z.Pairwise (fun i j => x i ≤ x j) := by simpa [z,cmp] using h
  have f (i) (hi : i ∈ z) (j) (hj : j ∈ z) :=
    dist i (m.mem_iff.mp hi) j (m.mem_iff.mp hj)
  generalize z = y at l n perm o f
  cases y with
  | nil => simp at l
  | cons i y =>
    cases y with
    | nil => simp at l
    | cons j y =>
      cases y with
      | nil => simp at l
      | cons k y =>
        cases y with
        | nil => simp at l
        | cons v y =>
          have q : y = [] := by simp at l;exact l
          subst y
          refine ⟨⟨i,j,k,v⟩,perm,?_⟩
          have p1 := f i (by simp) j (by simp)
          have p2 := f j (by simp) k (by simp)
          have p3 := f k (by simp) v (by simp)
          simp at o n
          simp only [Sorted]
          grind

def toRow (w : E → Quad V) : Row V E :=
  ⟨fun e => (w e).P,fun e => (w e).Q,fun e => (w e).R,fun e => (w e).U⟩

theorem across (r : E → Quad V) (tn : t.Nodup) (nd : ∀ e ∈ t, (r e).list.Nodup)
    (dist : ∀ e ∈ t, ∀ i ∈ (r e).list, ∀ j ∈ (r e).list, i ≠ j →
      x i + 2 ≤ x j ∨ x j + 2 ≤ x i)
    (cap : ∀ e ∈ t, ∀ i ∈ (r e).list, Box (A:F) (x i)) :
    ∃ (z : List E) (w : E → Quad V), z ⊆ t ∧ z.Nodup ∧ t.length ≤ fee A*z.length ∧
      (∀ e ∈ z, (w e).list.Perm (r e).list) ∧ Gap (toRow w) z x := by
  have pick (e : E) : ∃ q : Quad V, e ∈ t → q.list.Perm (r e).list ∧ Sorted x q := by
    by_cases he : e ∈ t
    · obtain ⟨v,hv⟩ := reassign (nd _ he) (dist _ he)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨r e,fun m => absurd m he⟩
  let w := fun e => (pick e).choose
  have t1 : Tower (toRow w) t x := fun _ he => ((pick _).choose_spec he).2
  have t2 (e) (he : e ∈ t) (i) (hi : i ∈ (w e).list) :=
    cap _ he _ (((pick e).choose_spec he).1.mem_iff.mp hi)
  obtain ⟨z,zt,zn,l,gap⟩ := t1.align tn (A:=A) (fun e he =>
    ⟨t2 _ he (w e).P (by simp [Quad.list]),t2 _ he (w e).Q (by simp [Quad.list]),
      t2 _ he (w e).R (by simp [Quad.list])⟩)
  exact ⟨z,w,zt,zn,l,fun e he => ((pick e).choose_spec (zt he)).1,gap⟩

end
end Aperture101.Net
