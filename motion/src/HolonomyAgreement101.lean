import HolonomyGauge101

/- Most points cannot have many simultaneous near matches in both pencils.
No chosen weights need to be uniformly bounded; the tests are relative. -/
namespace Array101.Hol
open Lean.Grind Classical Aperture101
noncomputable section
set_option maxHeartbeats 1000000
variable {V E K : Type} {r : Row V E} {s : List V} {t : List E}

section Counts

def total {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

theorem total_flip {α β : Type} (l : List α) (k : List β) (f : α → β → Nat) :
    total l (fun a => total k (f a)) = total k (fun b => total l fun a => f a b) := by
  induction l with
  | nil =>
    induction k <;> simp [total] at *
    assumption
  | cons a l ih =>
    have add (g h : β → Nat) :
        total k (fun b => g b + h b) = total k g + total k h := by
      clear ih
      induction k with
      | nil => rfl
      | cons b k hb => simp [total] at *; omega
    change total k (f a) + total l (fun a => total k (f a)) =
      total k (fun b => f a b + total l (fun a => f a b))
    rw [ih,add (f a) (fun b => total l fun a => f a b)]

theorem total_const {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    total l (fun a => k*f a) = k*total l f := by
  induction l with
  | nil => exact (Nat.mul_zero _).symm
  | cons a l ih =>
    change k*f a + total l (fun a => k*f a) = k*(f a+total l f)
    rw [ih,Nat.mul_add]

theorem total_le {α : Type} (l : List α) (f : α → Nat) (k : Nat)
    (h : ∀ a ∈ l, f a ≤ k) : total l f ≤ l.length*k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change f a + total l f ≤ (l.length+1)*k
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h a (by simp)) (ih (fun _ m => h _ (by simp [m])))

def select {α : Type} (l : List α) (f : α → Prop) :=
  l.filter (fun a => decide (f a))

theorem select_in {α : Type} {l : List α} {f : α → Prop} {a : α} (h : a ∈ select l f) :
    a ∈ l ∧ f a := ⟨(List.mem_filter.mp h).1,_root_.of_decide_eq_true (List.mem_filter.mp h).2⟩

def count {α : Type} (l : List α) (f : α → Prop) :=
  (l.filter (fun a => decide (f a))).length

def yes (p : Prop) := if p then 1 else 0

theorem count_total {α : Type} (l : List α) (f : α → Prop) :
    count l f = total l (fun a => yes (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a <;> simp [count,total,h,Nat.add_comm,yes] at * <;> assumption

theorem boxes (s : List V) (t : List E) (P Q : E → V → Prop) :
    total t (fun e => count s (P e)*count s (Q e)) =
      total s (fun u => total s (fun v => count t (fun e => P e u ∧ Q e v))) := by
  have single (e : E) : count s (P e)*count s (Q e) =
      total s (fun u => total s (fun v => yes (P e u ∧ Q e v))) := by
    rw [count_total s (P e),Nat.mul_comm,← total_const]
    apply congrArg (total s)
    funext u
    by_cases h : P e u
    · simp [h,count_total,yes]
    · simp only [h,false_and,yes,if_false,Nat.mul_zero]
      exact (show total s (fun _ => 0) = 0 by induction s <;> simp [total] at *; assumption).symm
  simp only [single]
  simp only [count_total]
  rw [total_flip t s (fun e u => total s (fun v => yes (P e u ∧ Q e v)))]
  apply congrArg (total s)
  funext u
  exact total_flip t s (fun e v => yes (P e u ∧ Q e v))

theorem mass_le (s : List V) (t : List E) (P Q : E → V → Prop)
    (J N : Nat) (cap : ∀ u ∈ s, ∀ v ∈ s,
      J*count t (fun e => P e u ∧ Q e v) ≤ N) :
    J * total t (fun e => count s (P e)*count s (Q e)) ≤ s.length^2*N := by
  rw [boxes s t,← total_const,Nat.pow_two,Nat.mul_assoc]
  refine total_le s _ _ ?_
  intro a ha
  rw [← total_const]
  exact total_le s _ _ (cap a ha)

end Counts


variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] {x w : V → K} {L δ η : K}

def Close (η a b : K) := a ≤ (1+η)*b ∧ b ≤ (1+η)*a

def visit (r : Row V E) (t : List E) (x w : V → K) (η : K)
    (slot : E → V) (e : E) (j : V) :=
  ∃ f ∈ t, slot f = slot e ∧ r.C f = j ∧
    Close η (report r x w (slot e) e) (report r x w (slot e) f)

def PairWise (r : Row V E) (t : List E) (slot : E → V) :=
  ∀ e ∈ t, ∀ f ∈ t, slot e = slot f → r.C e = r.C f → e = f

def combined (r : Row V E) (t : List E) (x w : V → K) (η : K) (u v : V) :=
  let P := fun e => (visit r t x w η r.A e u ∧ visit r t x w η r.B e v)
  select t P

theorem Close.via {a b c : K} (ep : 0 ≤ η) (small : η ≤ 1) (cp : 0 < c)
    (l : Close η a b) (r : Close η c b) : a ≤ (1+3*η)*c := by
  have l' := l.1
  have r' := OrderedRing.mul_le_mul_of_nonneg_left r.2 (show (0:K) ≤ 1+η by grind)
  have x := OrderedRing.mul_le_mul_of_nonneg_left small ep
  have y : (1+η)*(1+η) ≤ 1+3*η := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right y (Std.le_of_lt cp)
  grind

theorem same_slot {slot : E → V} {e f : E} {u : V}
    (ep : 0 ≤ η) (small : η ≤ 1)
    (simple : PairWise r t slot) (eq : slot e = slot f)
    (h₁ : visit r t x w η slot e u) (h₂ : visit r t x w η slot f u)
    (pos : 0 < report r x w (slot f) f) :
    report r x w (slot e) e ≤ (1+3*η)*report r x w (slot f) f := by
  obtain ⟨a,ha,sa,ca,qa⟩ := h₁
  obtain ⟨b,hb,sb,cb,qb⟩ := h₂
  have ab := simple _ ha _ hb ((sa.trans eq).trans sb.symm) (ca.trans cb.symm)
  rw [eq,ab] at qa
  rw [eq]
  exact Close.via ep small pos qa qb

theorem combined_tame (g : Gap r t x) (wp : ∀ i, 0 < w i)
    (sa : PairWise r t r.A) (sb : PairWise r t r.B)
    (ep : 0 ≤ η) (small : η ≤ 1) (u v : V) :
    Tame r (combined r t x w η u v) x w (3*η) := by
  intro i e he hi f hf fi
  obtain ⟨me,a,b⟩ := select_in he
  obtain ⟨mf,c,d⟩ := select_in hf
  rcases hi with rfl|rfl <;> rcases fi with i|i
  · have k := same_slot ep small sa i.symm a c (report_pos g wp mf)
    rwa [i] at k
  · have z := (g e me f mf).1
    rw [i] at z; grind
  · have z := (g f mf e me).1
    rw [i] at z; grind
  · have k := same_slot ep small sb i.symm b d (report_pos g wp mf)
    rwa [i] at k

/-- The total number of ordered pairs of matching C references per mark.
Under the two pairwise hypotheses each C reference specifies at most
one nearby mark in that pencil. -/
def agreement (r : Row V E) (s : List V) (t : List E) (x w : V → K) (η : K) :=
  total t fun e => count s (visit r t x w η r.A e) * count s (visit r t x w η r.B e)

theorem agreement_cap (s : List V) (J : Nat)
    (g : Gap r t x) (bin : Bound r t x L) (wp : ∀ i, 0 < w i)
    (sa : PairWise r t r.A) (sb : PairWise r t r.B)
    (ep : 0 ≤ η) (small : 3*η ≤ 1) (precision : 15*(3*η)*L^4 ≤ δ)
    (escape : ∀ l, l.Sublist t → s.length^2 ≤ J*l.length → ¬Four r l x δ) :
    J*agreement r s t x w η ≤ s.length^4 := by
  have box : s.length^2*s.length^2 = s.length^4 := by rw [← Nat.pow_add]
  rw [← box]
  apply mass_le
  intro u _ v _
  let G := combined r t x w η u v
  have sub : G.Sublist t := List.filter_sublist
  have good := combined_tame g wp sa sb ep (by grind) u v
  have bound : Bound r G x L := fun _ he => bin _ (sub.subset he)
  have flat := good.four (fun _ he _ hf => g _ (sub.subset he) _ (sub.subset hf))
      bound wp (by grind) small
  have low : ¬ s.length^2 ≤ J*G.length :=
    fun h => escape G sub h fun _ _ _ _ tr n => (flat _ _ _ _ tr n).widen precision
  exact Nat.le_of_lt (Nat.lt_of_not_ge low)

end
end Array101.Hol
#print axioms Array101.Hol.boxes
#print axioms Array101.Hol.combined_tame
#print axioms Array101.Hol.agreement_cap
