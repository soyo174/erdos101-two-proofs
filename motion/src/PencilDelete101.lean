import Std

/-! Deletion in an original (ambient) pencil. The family being thinned
can already be a strict sublist; the interval test is never recounted
after deleting bad starts. -/
namespace Array101.Pencil
open Lean.Grind Std Classical
attribute [local instance] Semiring.natCast
noncomputable section
set_option maxHeartbeats 1000000
variable {E V R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {l : List E} {r : E → V} {τ x : E → R}
  {near : E → E → Prop} {δ : R} {k : Nat}

def part (r : E → V) (u : V) (l : List E) := l.filter fun e => decide (r e = u)

def between (r : E → V) (x : E → R) (e f : E) (l : List E) :=
  l.filter fun j => decide (r j = r e ∧ x e ≤ x j ∧ x j ≤ x f)

def Short (l : List E) (r : E → V) (x : E → R) (near : E → E → Prop) (k : Nat) :=
  ∀ e ∈ l, ∀ f ∈ l, near e f → (between r x e f l).length ≤ k

/-- A monotone cumulative variation bounded by a budget for each row. -/
structure Ticket (l : List E) (r : E → V) (x τ : E → R) (b : V → R) where
  level : E → R
  pos : ∀ u, 0 ≤ b u
  box : ∀ e ∈ l, 0 ≤ level e ∧ level e ≤ b (r e)
  dom : ∀ e ∈ l, ∀ f ∈ l, r e = r f → x e ≤ x f →
    τ f - τ e ≤ level f - level e ∧ τ e - τ f ≤ level f - level e

def Bad (l : List E) (r : E → V) (x τ : E → R) (near : E → E → Prop)
    (δ : R) (e : E) := ∃ f ∈ l, r e = r f ∧ x e ≤ x f ∧ near e f ∧
      (δ < τ f - τ e ∨ δ < τ e - τ f)

omit [CommRing R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem min_on (l : List E) (x : E → R) (p : l ≠ []) :
    ∃ e ∈ l, ∀ f ∈ l, x e ≤ x f := by
  induction l with
  | nil => exact False.elim (p rfl)
  | cons e t ih =>
    by_cases et : t = []
    · subst t; exact ⟨e,by simp,by simp⟩
    obtain ⟨a,h,tiny⟩ := ih et
    rcases (show x e ≤ x a ∨ x a ≤ x e from Std.le_total) with he|ha
    · refine ⟨e,by simp,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|m
      · exact Std.le_refl _
      exact Std.le_trans he (tiny f m)
    · refine ⟨a,List.mem_cons_of_mem _ h,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|m
      · exact ha
      exact tiny f m

theorem partition (p : E → Bool) (l : List E) :
    (l.filter p).length + (l.filter fun e => !(p e)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

theorem Ticket.row {b : V → R} (T : Ticket l r x τ b) (u : V) (dp : 0 < δ)
    (width : Short l r x near k) (F : List E) (sub : F.Sublist l)
    (s : ∀ e ∈ F, r e = u) (bad : ∀ e ∈ F, Bad l r x τ near δ e)
    (a : R) (ac : a ≤ b u) (lo : ∀ e ∈ F, a ≤ T.level e) :
    (F.length : R)*δ ≤ (k : R)*(b u - a) := by
  by_cases nul : F = []
  · subst F
    simp only [List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
    exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by grind)
  obtain ⟨e,he,hmin⟩ := min_on F x nul
  obtain ⟨f,hf,eq,slope,close,jump⟩ := bad e he
  let keep := fun j => decide (x f < x j)
  let G := F.filter keep
  let H := F.filter fun j => !(keep j)
  have hpart : G.length + H.length = F.length := partition keep F
  have loss : H.length ≤ k := by
    have t : H.Sublist (between r x e f l) := by
      let p := fun j => decide (r j = r e ∧ x e ≤ x j ∧ x j ≤ x f)
      have ll : H.filter p = H := List.filter_eq_self.mpr (by
        intro j hj
        obtain ⟨h,hn⟩ := List.mem_filter.mp hj
        have hx : ¬ x f < x j := by simpa [keep] using hn
        exact decide_eq_true ⟨(s j h).trans (s e he).symm,hmin j h,by grind⟩)
      exact ll ▸ List.Sublist.filter p
        (show H.Sublist l from List.filter_sublist.trans sub)
    exact Nat.le_trans t.length_le (width e (sub.subset he) f hf close)
  have dec : G.length < F.length := by
    have h : e ∈ H := List.mem_filter.mpr ⟨he,by simp [keep]; grind⟩
    have := List.length_pos_of_mem h
    omega
  have subG : G.Sublist F := List.filter_sublist
  have next : T.level f ≤ b u := by
    rw [← s e he,eq]
    exact (T.box _ hf).2
  have mon : ∀ j ∈ G, T.level f ≤ T.level j := by
    intro j hj
    obtain ⟨mem,high⟩ := List.mem_filter.mp hj
    have pr := T.dom f hf j (sub.subset mem)
      (eq.symm.trans ((s e he).trans (s j mem).symm)) (Std.le_of_lt (of_decide_eq_true high))
    grind
  have smaller := Ticket.row T u dp width G (subG.trans sub)
    (fun j h => s _ (subG.subset h)) (fun j h => bad _ (subG.subset h)) _ next mon
  have gain : a + δ ≤ T.level f := by
    have v := T.dom e (sub.subset he) f hf eq slope
    have q := lo e he
    grind
  have z := OrderedRing.mul_le_mul_of_nonneg_left gain
    (OrderedRing.natCast_nonneg (R := R) (a := k))
  have y := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le _ _ loss) (Std.le_of_lt dp)
  rw [← hpart,Semiring.natCast_add]
  grind
termination_by F.length
decreasing_by exact dec

theorem Ticket.mass {b : V → R} (T : Ticket l r x τ b) (s : List V) (dp : 0 < δ)
    (width : Short l r x near k) (F : List E) (sub : F.Sublist l)
    (ground : ∀ e ∈ F, r e ∈ s) (bad : ∀ e ∈ F, Bad l r x τ near δ e) :
    (F.length : R)*δ ≤ (k : R)*(s.map b).sum := by
  induction s generalizing F with
  | nil =>
    have h : F = [] := by
      cases F with
      | nil => rfl
      | cons e t => exact False.elim (List.not_mem_nil (ground e (by simp)))
    rw [h]
    simp only [List.length_nil,Semiring.natCast_zero,List.map_nil,List.sum_nil]
    grind
  | cons u s ih =>
    let p := fun e => decide (r e = u)
    let H := F.filter p
    let G := F.filter fun e => !(p e)
    have hpart : H.length + G.length = F.length := partition p F
    have sl : H.Sublist F := List.filter_sublist
    have sr : G.Sublist F := List.filter_sublist
    have left := T.row u dp width H (sl.trans sub)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
      (fun e h => bad e (sl.subset h)) 0 (T.pos u)
      (fun e h => (T.box e (sub.subset (sl.subset h))).1)
    have rest : ∀ e ∈ G, r e ∈ s := by
      intro e he
      obtain ⟨m,n⟩ := List.mem_filter.mp he
      have h := List.mem_cons.mp (ground e m)
      have ne : r e ≠ u := by simpa [p] using n
      exact h.resolve_left ne
    have right := ih G (sr.trans sub) rest (fun e h => bad e (sr.subset h))
    rw [← hpart,Semiring.natCast_add,List.map_cons,List.sum_cons]
    grind

def Quiet (r : E → V) (τ : E → R) (near : E → E → Prop) (δ : R) (G : List E) :=
  ∀ e ∈ G, ∀ f ∈ G, r e = r f → near e f →
    τ e - τ f ≤ δ ∧ τ f - τ e ≤ δ

theorem Ticket.erase {b : V → R} (T : Ticket l r x τ b) (s : List V)
    (ground : ∀ e ∈ l, r e ∈ s) (dp : 0 < δ) (width : Short l r x near k)
    (symm : ∀ e ∈ l, ∀ f ∈ l, r e = r f → near e f → near f e)
    (F : List E) (sub : F.Sublist l) :
    ∃ G : List E, G.Sublist F ∧ Quiet r τ near δ G ∧
      (F.length : R)*δ ≤ (G.length : R)*δ + (k : R)*(s.map b).sum := by
  let p := fun e => decide (Bad l r x τ near δ e)
  let H := F.filter p
  let G := F.filter fun e => !(p e)
  have hpart : H.length + G.length = F.length := partition p F
  have sl : H.Sublist F := List.filter_sublist
  have sr : G.Sublist F := List.filter_sublist
  have loss := T.mass s dp width H (sl.trans sub)
    (fun e h => ground e (sub.subset (sl.subset h)))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have keeps (e) (h : e ∈ G) : ¬ Bad l r x τ near δ e := by
    simpa [p] using (List.mem_filter.mp h).2
  refine ⟨G,sr,?_,?_⟩
  · intro e he f hf re band
    have ef := sub.subset (sr.subset he)
    have ff := sub.subset (sr.subset hf)
    rcases (show x e ≤ x f ∨ x f ≤ x e from Std.le_total) with h|h
    · have u : ¬ (δ < τ f - τ e ∨ δ < τ e - τ f) :=
        fun z => keeps _ he ⟨f,ff,re,h,band,z⟩
      grind
    · have v : ¬ (δ < τ e - τ f ∨ δ < τ f - τ e) :=
        fun z => keeps _ hf ⟨e,ef,re.symm,h,symm e ef f ff re band,z⟩
      grind
  · rw [← hpart,Semiring.natCast_add]
    grind

theorem thin {r' : E → V} {near' : E → E → Prop} {b c : V → R} {D : Nat}
    (A : Ticket l r x τ b) (B : Ticket l r' x τ c) (s : List V)
    (ground : ∀ e ∈ l, r e ∈ s ∧ r' e ∈ s) (dp : 0 < δ)
    (first : Short l r x near k) (second : Short l r' x near' k)
    (symm : ∀ e ∈ l, ∀ f ∈ l, r e = r f → near e f → near f e)
    (symm' : ∀ e ∈ l, ∀ f ∈ l, r' e = r' f → near' e f → near' f e)
    (dense : s.length^2 ≤ D*l.length)
    (room : 2*(D : R)*(k : R)*((s.map b).sum + (s.map c).sum) ≤ δ*(s.length : R)^2) :
    ∃ G : List E, G.Sublist l ∧ s.length^2 ≤ (2*D)*G.length ∧
      Quiet r τ near δ G ∧ Quiet r' τ near' δ G := by
  obtain ⟨H,h,q,v⟩ := A.erase s (fun e he => (ground e he).1) dp first symm l
    (List.Sublist.refl _)
  obtain ⟨G,g,q',u⟩ := B.erase s (fun e he => (ground e he).2) dp second symm' H h
  refine ⟨G,g.trans h,?_,fun e he f hf => q e (g.subset he) f (g.subset hf),q'⟩
  have size := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ dense
  rw [Semiring.natCast_pow,Semiring.natCast_mul] at size
  have z := OrderedRing.mul_le_mul_of_nonneg_right size (Std.le_of_lt dp)
  have a := OrderedRing.mul_le_mul_of_nonneg_left v
    (OrderedRing.natCast_nonneg (R := R) (a := D))
  have a' := OrderedRing.mul_le_mul_of_nonneg_left u
    (OrderedRing.natCast_nonneg (R := R) (a := D))
  apply Nat.le_of_not_gt
  intro gt
  have lc := OrderedRing.natCast_lt_natCast_of_lt (R := R) _ _ gt
  rw [Semiring.natCast_pow,Semiring.natCast_mul,Semiring.natCast_mul,
    ← Semiring.ofNat_eq_natCast 2] at lc
  have := OrderedRing.mul_lt_mul_of_pos_right lc dp
  grind

end
end Array101.Pencil
#print axioms Array101.Pencil.Ticket.row
#print axioms Array101.Pencil.Ticket.mass
#print axioms Array101.Pencil.Ticket.erase
#print axioms Array101.Pencil.thin
