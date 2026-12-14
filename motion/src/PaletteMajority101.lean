import Std
namespace Array101.Palette
open Classical
noncomputable section
variable {V M T E : Type}

def cnt (u : V → Bool) (b : Bool) (s : List V) : Nat :=
  (s.filter fun i => u i == b).length

theorem complement (u : V → Bool) (b : Bool) (s : List V) :
    cnt u b s + cnt u (!b) s = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    unfold cnt at *
    cases et : u i <;> cases b <;> simp [et] at * <;> omega

theorem sub_cnt {A B : List V} (d : A.Nodup) (h : A ⊆ B) (u : V → Bool)
    (b : Bool) : cnt u b A ≤ cnt u b B :=
  (d.sublist List.filter_sublist).length_le_of_subset (List.filter_subset _ h)

theorem overbook {U : Type} {r s : U → List V} {A B : Nat} {L : List U}
    (h : ∀ u∈L, A * (r u).length ≤ B * (s u).length) :
    A * (L.flatMap r).length ≤ B * (L.flatMap s).length := by
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
      Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

def mixed (labels : M → List V) (u : V → Bool) (e : M) : Bool :=
  decide (∃i∈labels e, ∃j∈labels e, u i ≠ u j)

structure Book (V M T : Type) where
  labels : M → List V
  sh : T → List V
  rows : T → List M
  D : Nat
  z : Nat
  clean : ∀ t, (rows t).Nodup
  cover : ∀ t, ∀ e∈rows t, labels e ⊆ sh t
  density : ∀ t, (sh t).length * (sh t).length ≤ D * (rows t).length
  degree : ∀ t, ∀ i∈sh t, ((rows t).filter fun e => decide (i ∈ labels e)).length ≤ (sh t).length

def off {G : Type} (u : V → G) (v : G) (i : V) : Bool := decide (u i ≠ v)
theorem off_eq {G : Type} (u : V → G) (v : G) (i : V) : off u v i = true ↔ u i ≠ v := by simp [off]

def Agree {G : Type} (X : Book V M T) (u : V → G) (h : T → G) : Prop :=
  ∀ t, X.z * ((X.sh t).filter (off u (h t))).length ≤ (X.sh t).length

variable {X : Book V M T} {u : V → Bool} {h : T → Bool}

theorem Agree.bad (a : Agree X u h) (t : T) :
    X.z * ((X.rows t).filter (mixed X.labels u)).length ≤ X.D * (X.rows t).length := by
  let f := fun i => (X.rows t).filter fun e => decide (i ∈ X.labels e)
  let L := (X.sh t).filter (off u (h t))
  have sub : (X.rows t).filter (mixed X.labels u) ⊆ L.flatMap f := by
    intro e he
    obtain ⟨e₀, mix⟩ := List.mem_filter.mp he
    obtain ⟨i,hi,j,hj,off⟩ := of_decide_eq_true mix
    have case1 (p : V) (hp : p ∈ X.labels e) (test : u p ≠ h t) : e ∈ L.flatMap f :=
      List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨X.cover t e e₀ hp,(off_eq _ _ _).mpr test⟩,
        List.mem_filter.mpr ⟨e₀,decide_eq_true hp⟩⟩
    by_cases p : u i = h t
    · exact case1 j hj fun w => off (p.trans w.symm)
    exact case1 i hi p
  have hs (l : List V) (c : l ⊆ X.sh t) : (l.flatMap f).length ≤ l.length * (X.sh t).length := by
    induction l with
    | nil => simp
    | cons i s ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ h => c (List.mem_cons_of_mem _ h))) (X.degree t i (c List.mem_cons_self))
  have p := Nat.le_trans (((X.clean t).sublist List.filter_sublist).length_le_of_subset sub)
    (hs L List.filter_sublist.subset)
  refine Nat.le_trans (Nat.mul_le_mul_left X.z p) ?_
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (a t)) (X.density t)

structure Bridge (X : Book V M T) (q : Nat) (A B : List V) where
  H : Nat
  localRows : List M
  books : List T
  clean : localRows.Nodup
  sub : localRows ⊆ books.flatMap X.rows
  cut : ∀ u : V → Bool, ∀ b, cnt u b A * cnt u (!b) B ≤
    H * (localRows.filter (mixed X.labels u)).length
  gap : 2 * X.D * H * (books.flatMap X.rows).length < X.z * (q * min A.length B.length)

theorem Bridge.bound {q : Nat} {A B : List V} (y : Bridge X q A B) (a : Agree X u h)
    (b : Bool) :
    2 * (cnt u b A * cnt u (!b) B) < q * min A.length B.length := by
  let pred := mixed X.labels u
  have lo : (y.localRows.filter pred).length ≤
      (y.books.flatMap fun t=> (X.rows t).filter pred).length := by
    rw [← List.filter_flatMap]
    exact (y.clean.sublist List.filter_sublist).length_le_of_subset (List.filter_subset pred y.sub)
  have hi := Nat.le_trans (Nat.mul_le_mul_left X.z lo)
    (overbook (r:=fun t=> (X.rows t).filter pred) (s:=X.rows) (fun t _=>a.bad t))
  apply Nat.lt_of_mul_lt_mul_left (a := X.z)
  refine Nat.lt_of_le_of_lt ?_ y.gap
  refine Nat.le_trans (Nat.mul_le_mul_left X.z (Nat.mul_le_mul_left 2 (y.cut u b))) ?_
  simpa only [pred,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (2*y.H) hi
variable {q : Nat} {A B : List V}

theorem Bridge.vote (y : Bridge X q A B) (a : Agree X u h)
    (lo : 2*q ≤ min A.length B.length) :
    ∃ b, cnt u (!b) A < q ∧ cnt u (!b) B < q := by
  obtain ⟨b,hb⟩ : ∃ b, A.length ≤ 2 * cnt u b A := by
    have p : cnt u true A + cnt u false A = A.length := complement u true A
    by_cases h₁ : A.length ≤ 2*cnt u true A
    · exact ⟨true,h₁⟩
    exact ⟨false,by omega⟩
  have wb : cnt u (!b) B < q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=min A.length B.length)
    have e := y.bound a b
    rw [← Nat.mul_assoc,Nat.mul_comm (2 * _)] at e
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) e
  have h₁ := complement u b B
  have wa : cnt u (!b) A < q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=min A.length B.length)
    have e := y.bound a (!b)
    rw [Bool.not_not,Nat.mul_left_comm] at e
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) e
  exact ⟨b,wa,wb⟩

theorem align {b c : Bool} {L : List V} {r : Nat} (l : L.Nodup)
    (ha : L ⊆ A) (hb : L ⊆ B)
    (sa : cnt u (!b) A < q) (sb : cnt u (!c) B < r) (fit : q+r ≤ L.length) : b = c := by
  have k := Nat.lt_of_le_of_lt (sub_cnt l ha u (!b)) sa
  have t := Nat.lt_of_le_of_lt (sub_cnt l hb u (!c)) sb
  by_cases w : b = c
  · exact w
  have z : (!c) = b := by cases b <;> cases c <;> simp_all
  rw [z] at t
  have := complement u b L
  omega

structure Tree (X : Book V M T) (E : Type) where
  top : Nat
  q : Nat → Nat
  A : E → Nat → List V
  B : E → Nat → List V
  host : E → T
  full : ∀ e, ∀ j, j ≤ top → 2*q j ≤ min (A e j).length (B e j).length
  node : ∀ e, ∀ j, j ≤ top → Bridge X (q j) (A e j) (B e j)
  clean : ∀ e, ∀ j, j ≤ top → (A e j).Nodup
  step : ∀ e, ∀ j, j<top → A e j ⊆ A e (j+1)
  join : ∀ e, ∀ j, j<top → q j + q (j+1) ≤ (A e j).length
  head : ∀ e f, Bridge X (q top) (A e top) (B f top)
  seed : E → List V
  init : ∀ e, (seed e).Nodup ∧ seed e ⊆ B e 0 ∧ seed e ⊆ X.sh (host e)
  large : ∀ e, X.z * q 0 + (X.sh (host e)).length < X.z * (seed e).length

theorem Tree.base (Y : Tree X E) (a : Agree X u h) (e : E) :
    cnt u (!(h (Y.host e))) (Y.B e 0) < Y.q 0 := by
  obtain ⟨b,_,hb⟩ := (Y.node e 0 (Nat.zero_le _)).vote a (Y.full e 0 (Nat.zero_le _))
  let t := Y.host e
  have ea : cnt u (!(h t)) (X.sh t) = ((X.sh t).filter (off u (h t))).length := by
    have ht : (fun i => u i == !(h t)) = off u (h t) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [off_eq]
      cases u i <;> cases h t <;> decide
    rw [cnt,ht]
  have hs : Y.q 0 + (cnt u (!(h t)) (X.sh t) + 1) ≤ (Y.seed e).length := by
    rw [ea]
    have d : Y.q 0 + ((X.sh t).filter (off u (h t))).length < (Y.seed e).length :=
      Nat.lt_of_mul_lt_mul_left (a:=X.z) (by rw [Nat.mul_add]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (a t) _) (Y.large e))
    omega
  have z : b = h t := align (Y.init e).1 (Y.init e).2.1 (Y.init e).2.2 hb
    (Nat.lt_succ_self _) hs
  exact z ▸ hb

theorem Tree.up (Y : Tree X E) (a : Agree X u h) (e : E) (j : Nat) (hj : j ≤ Y.top) :
    cnt u (!(h (Y.host e))) (Y.A e j) < Y.q j ∧
    cnt u (!(h (Y.host e))) (Y.B e j) < Y.q j := by
  induction j with
  | zero =>
    obtain ⟨b,p,r⟩ := (Y.node e 0 hj).vote a (Y.full e 0 hj)
    have hh := Y.base a e
    by_cases k : b = h (Y.host e)
    · exact k ▸ And.intro p r
    have ne : (!b) = h (Y.host e) := by cases b <;> cases d : h (Y.host e) <;> simp_all
    rw [ne] at r
    have := Y.full e 0 hj
    have := complement u (h (Y.host e)) (Y.B e 0)
    omega
  | succ j ih =>
    obtain ⟨b,p,r⟩ := (Y.node e (j+1) hj).vote a (Y.full e (j+1) hj)
    have eq := align (Y.clean e j (by omega)) (List.Subset.refl _) (Y.step e j hj)
      (ih (by omega)).1 p (Y.join e j hj)
    rw [eq]
    exact ⟨p,r⟩

theorem Tree.binary (Y : Tree X E) (a : Agree X u h) (e f : E) :
    h (Y.host e) = h (Y.host f) := by
  have y := Y.head e f
  have k := Y.full e Y.top (Nat.le_refl _)
  have r := Y.full f Y.top (Nat.le_refl _)
  obtain ⟨b,p,q⟩ := y.vote a (by omega)
  have prove {A : List V} {i : Bool} (p : cnt u (!i) A < Y.q Y.top)
      (m : cnt u (!b) A < Y.q Y.top) (q : 2 * Y.q Y.top ≤ A.length) : i = b := by
    by_cases g : i = b
    · exact g
    have z : (!i) = b := by cases i <;> cases b <;> simp_all
    rw [z] at p
    have := complement u b A
    omega
  have m := prove (Y.up a e _ (Nat.le_refl _)).1 p (by omega)
  have n := prove (Y.up a f _ (Nat.le_refl _)).2 q (by omega)
  exact m.trans n.symm

/-- A single tree works for every codomain and every test. No hypothesis about
the union of the exceptional label sets of different tests is needed. -/
theorem Tree.simultaneous (Y : Tree X E) {G : Type} {v : V → G} {g : T → G}
    (a : Agree X v g) (e f : E) : g (Y.host e) = g (Y.host f) := by
  let d := fun j : G => decide (j = g (Y.host e))
  have h : Agree X (fun i => d (v i)) (fun t => d (g t)) := by
    intro t
    let b := off (fun i => d (v i)) (d (g t))
    have z (l : List V) : (l.filter b).length ≤ (l.filter (off v (g t))).length := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons i l ih =>
        have k : b i = true → off v (g t) i = true := by
          intro hh
          rw [off_eq]
          intro m
          have u := (off_eq _ _ _).mp hh
          exact u (congrArg d m)
        rw [List.filter_cons,List.filter_cons]
        cases t₁ : b i <;> cases t₂ : off v (g t) i <;> simp_all <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ (z (X.sh t))) (a t)
  have l : d (g (Y.host e)) = d (g (Y.host f)) := Y.binary h e f
  have t : d (g (Y.host e)) = true := decide_eq_true rfl
  exact (of_decide_eq_true (show d (g (Y.host f)) = true from l.symm.trans t)).symm

end
end Array101.Palette
#print axioms Array101.Palette.Tree.simultaneous