import AbelDensityGrid101
import AbelGrid101

/-! Removing noninjective fibers. Only one of the three original code
maps has to be injective, and only on the labels actually used. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}


omit [IntModule G] in
def fiber (s : List V) (a : V → G) (u : G) := select s (fun v => a v = u)

omit [IntModule G] in
def ink (s : List V) (a : V → G) (v : V) := (fiber s a (a v)).idxOf v

omit [IntModule G] in
theorem ink_in {u : V} (hu : u ∈ s) (a : V → G) :
    ink s a u < (fiber s a (a u)).length :=
  List.idxOf_lt_length_iff.mpr (selected.mpr ⟨hu,rfl⟩)

omit [IntModule G] in
theorem ink_unique {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    (eq : a u = a v) (same : ink s a u = ink s a v) : u = v := by
  have h := ink_in hu a
  unfold ink at same h
  rw [eq] at same h
  have u1 := List.getElem_idxOf h
  simp only [same] at u1
  exact u1.symm.trans (List.getElem_idxOf (ink_in hv a))

def shade (d : Nat) := 2*d*(2*d)

omit [IntModule G] in
theorem prune (X Y : E → V) (sn : s.Nodup) (nd : t.Nodup)
    (pop : 0 < s.length) (dense : s.length*s.length ≤ d*t.length)
    (gr : ∀ e ∈ t, X e ∈ s ∧ Y e ∈ s)
    (unique : ∀ e ∈ t, ∀ j ∈ t, a (X e) = a (X j) → Y e = Y j → e = j) :
    ∃ l : List E, l.Sublist t ∧ s.length*s.length ≤ shade d * l.length ∧
      ∀ e ∈ l, ∀ j ∈ l, a (X e) = a (X j) → X e = X j := by
  let fair := fun e => (fiber s a (a (X e))).length ≤ 2*d
  let expensive := select t (fun e => ¬fair e)
  let bill := fun e => fiber s a (a (X e))
  have poor : expensive.length * (2*d) ≤ s.length*s.length := by
    have ok : ∀ e ∈ expensive, 2*d ≤ (bill e).length :=
      fun e he => Nat.le_of_lt (Nat.lt_of_not_ge (select_in he).2)
    apply Nat.le_trans (tagsRich (d:=1) (f:=bill) (fun e he => by
      rw [Nat.one_mul]; exact ok e he))
    rw [Nat.one_mul,← box_length]
    have fine : expensive.Nodup := List.filter_sublist.nodup nd
    apply charge (f:=fun z : E × V => (z.2,Y z.1)) (tagsClean fine
      (fun _ _ => List.filter_sublist.nodup sn))
    · intro z hz
      obtain ⟨m,H⟩ := tagged.mp hz
      exact mem_box.mpr ⟨(select_in H).1,(gr _ (select_in m).1).2⟩
    · intro z hz y hy eq
      obtain ⟨i,u⟩ := tagged.mp hz
      obtain ⟨j,v⟩ := tagged.mp hy
      have a' : a z.2 = a (X z.1) := (select_in u).2
      have b' : a y.2 = a (X y.1) := (select_in v).2
      obtain ⟨m,h⟩ := Prod.mk.inj eq
      exact Prod.ext (unique _ (select_in i).1 _ (select_in j).1
        (a'.symm.trans ((congrArg a m).trans b')) h) m
  have split : count t fair + expensive.length = t.length := cntSplit t fair
  have kept : s.length*s.length ≤ 2*d*count t fair := by
    rw [← split,Nat.mul_add] at dense
    rw [Nat.mul_comm,Nat.mul_assoc] at poor
    rw [Nat.mul_assoc]
    omega
  have good : 0 < count t fair := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos pop pop) kept)
  let Q := fun i e => fair e ∧ ink s a (X e) = i
  have paid : ∀ e ∈ t, fair e → ∃ i ∈ List.range (2*d), Q i e := by
    intro e he h
    exact ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le (ink_in (gr e he).1 a) h),h,rfl⟩
  obtain ⟨i,_,many⟩ := witness (Q:=Q) paid good
  rw [List.length_range] at many
  refine ⟨select t (Q i),List.filter_sublist,?_,?_⟩
  · rw [shade,Nat.mul_assoc (2*d)]
    exact Nat.le_trans kept (Nat.mul_le_mul_left _ many)
  intro e he j hj eq
  obtain ⟨m,_,e'⟩ := select_in he
  obtain ⟨h,_,j'⟩ := select_in hj
  exact ink_unique (gr _ m).1 (gr _ h).1 eq (e'.trans j'.symm)

structure Weak (t : List E) (r : Row V E) (a b c : V → G) : Prop where
  col : ∀ e ∈ t, a (r.A e) + b (r.B e) = c (r.C e)
  inj : ∀ e ∈ t, ∀ f ∈ t, c (r.C e) = c (r.C f) → r.C e = r.C f
  ac : ∀ e ∈ t, ∀ f ∈ t, r.A e = r.A f → r.C e = r.C f → e = f
  bc : ∀ e ∈ t, ∀ f ∈ t, r.B e = r.B f → r.C e = r.C f → e = f

theorem Weak.trim (h : Weak t r a b c) (sn : s.Nodup) (nd : t.Nodup)
    (pop : 0 < s.length) (dense : s.length*s.length ≤ d*t.length) (gr : Ground r s t) :
    ∃ l : List E, l.Sublist t ∧ s.length*s.length ≤ shade (shade d) * l.length ∧
      Code l r (a ∘ r.A) (b ∘ r.B) (c ∘ r.C) ∧
      ∀ e ∈ l, ∀ j ∈ l, a (r.A e) = a (r.A j) → b (r.B e) = b (r.B j) → e = j := by
  have left : ∀ e ∈ t, ∀ j ∈ t, a (r.A e) = a (r.A j) → r.B e = r.B j → e = j := by
    intro e he j hj u v
    apply h.bc _ he _ hj v
    apply h.inj _ he _ hj
    rw [← h.col _ he,← h.col _ hj,u,v]
  have right : ∀ e ∈ t, ∀ j ∈ t, b (r.B e) = b (r.B j) → r.A e = r.A j → e = j := by
    intro e he j hj u v
    apply h.ac _ he _ hj v
    apply h.inj _ he _ hj
    rw [← h.col _ he,← h.col _ hj,u,v]
  obtain ⟨L,l,lc,lx⟩ := prune r.A r.B sn nd pop dense
    (fun e he => ⟨(gr e he).1,(gr e he).2.1⟩) left
  obtain ⟨M,m,mc,mx⟩ := prune (a:=b) r.B r.A sn (l.nodup nd) pop lc
    (fun e he => ⟨(gr _ (l.subset he)).2.1,(gr _ (l.subset he)).1⟩)
    (fun _ he _ hj => right _ (l.subset he) _ (l.subset hj))
  have u := m.trans l
  refine ⟨M,u,mc,⟨?_,?_,?_,fun e he => h.col _ (u.subset he)⟩,?_⟩
  · exact fun _ he _ hj => ⟨congrArg a,lx _ (m.subset he) _ (m.subset hj)⟩
  · exact fun _ he _ hj => ⟨congrArg b,mx _ he _ hj⟩
  · exact fun _ he _ hj => ⟨congrArg c,h.inj _ (u.subset he) _ (u.subset hj)⟩
  exact fun _ he _ hj p q => left _ (u.subset he) _ (u.subset hj) p (mx _ he _ hj q)

end
end Array101.Abel

#print axioms Array101.Abel.Weak.trim