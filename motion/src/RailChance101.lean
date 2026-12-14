import RailPlanar101
namespace Array101.Rail
open Lean.Grind Classical Array101.Hol Array101.OrderCut
open Array101.Abel (charge box cleanBox cntSplit selected box_length mem_box)
noncomputable section
set_option maxHeartbeats 850000
variable {α β : Type} {t u : List α} {g h : List α → Nat} {b d : Nat}

def sumAt (b : Nat) : List α → (List α → Nat) → Nat
  | [],f => f []
  | x::l,f => sumAt b l (fun r => f (x::r))+b*sumAt b l f

theorem sum_mono (low : ∀s:List α, s.Sublist t→g s≤h s) (b : Nat) :
    sumAt b t g≤sumAt b t h := by
  induction t generalizing g h with
  | nil => exact low [] (.refl _)
  | cons x t ih =>
    rw [sumAt,sumAt]
    exact Nat.add_le_add (ih (fun _ a => low _ (.cons_cons x a)))
      (Nat.mul_le_mul_left _ (ih (fun _ a => low _ (.cons x a))))

theorem sum_eq (low : ∀s:List α, s.Sublist t→g s=h s) (b : Nat) :
    sumAt b t g=sumAt b t h := by
  exact Nat.le_antisymm (sum_mono (fun s a => Nat.le_of_eq (low s a)) _)
    (sum_mono (fun s a => Nat.le_of_eq (low s a).symm) _)

theorem sum_plus (b : Nat) (t : List α) (g h : List α → Nat) :
    sumAt b t (fun s => g s + h s)=sumAt b t g+sumAt b t h := by
  induction t generalizing g h with
  | nil => rfl
  | cons x t ih =>
    rw [sumAt,sumAt,sumAt,ih (fun s => g (x::s)) (fun s => h (x::s)),ih g h]
    grind

theorem sum_scale (b : Nat) (t : List α) (k : Nat) (g : List α → Nat) :
    sumAt b t (fun s => k*g s)=k*sumAt b t g := by
  induction t generalizing g with
  | nil => rfl
  | cons x t ih =>
    rw [sumAt,sumAt,ih (fun s => g (x::s)),ih g]
    grind

theorem sum_zero (b : Nat) (t : List α) : sumAt b t (fun _ => 0) = 0 := by
  induction t with
  | nil => rfl
  | cons x t ih => rw [sumAt,ih];grind

theorem prob (nd : t.Nodup) (un : u.Nodup) (sub : u⊆t) (b : Nat) :
    (b+1)^u.length*sumAt b t (fun s => yes (u⊆s))=(b+1)^t.length := by
  induction t generalizing u with
  | nil =>
    have : u=[] := by cases u <;> simp_all
    subst u; simp [sumAt,yes]
  | cons x t ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [sumAt,List.length_cons,Nat.pow_succ]
    by_cases mem : x∈u
    · let u' := u.erase x
      have ub : u'⊆t := by
        intro z hz
        have lt : z≠x := by intro e;subst z;exact (List.Nodup.not_mem_erase un) hz
        exact (List.mem_cons.mp (sub (List.mem_of_mem_erase hz))).resolve_left lt
      have eq : ∀s:List α,u⊆x::s ↔ u'⊆s := by
        intro s
        constructor
        · intro a z hz
          have lt : z≠x := by intro e;subst z;exact (List.Nodup.not_mem_erase un) hz
          exact (List.mem_cons.mp (a (List.mem_of_mem_erase hz))).resolve_left lt
        intro a z hz
        by_cases he : z=x
        · simp [he]
        exact List.mem_cons_of_mem _ (a ((List.mem_erase_of_ne he).mpr hz))
      have z : sumAt b t (fun s => yes (u⊆s))=0 := by
        rw [←sum_zero b t]
        apply sum_eq
        intro s ss
        have h : ¬u⊆s := fun u => no (ss.subset (u mem))
        simp [h,yes]
      have len : u.length=u'.length+1 := by
        have := List.length_erase_of_mem mem
        have := List.length_pos_of_mem mem
        unfold u'
        omega
      rw [z,len,Nat.pow_succ,show (fun s:List α => yes (u⊆x::s))=(fun s:List α => yes (u'⊆s))
        by funext s;rw [eq],←ih nd (un.erase x) ub]
      grind
    · have ub : u⊆t := by
        intro z hz
        exact (List.mem_cons.mp (sub hz)).resolve_left (by intro e;subst z; contradiction)
      have eq : ∀s:List α,u⊆x::s ↔ u⊆s := by
        intro s
        constructor
        · intro a z hz
          exact (List.mem_cons.mp (a hz)).resolve_left (by intro e;subst z; contradiction)
        exact fun a => List.Subset.trans a (List.subset_cons_of_subset _ (List.Subset.refl _))
      rw [show (fun s:List α => yes (u⊆x::s))=(fun s:List α => yes (u⊆s))
        by funext s;rw [eq],←ih nd un ub]
      grind

theorem expected (nd : t.Nodup) (b k : Nat) (l : List β) (f : β→List α)
    (ok : ∀i∈l,(f i).Nodup ∧ f i⊆t ∧ (f i).length=k) :
    (b+1)^k*sumAt b t (fun s => count l (fun i => f i⊆s))=l.length*(b+1)^t.length := by
  simp only [count_total]
  induction l with
  | nil => change _*sumAt b t (fun _ => 0)=0*_;rw [sum_zero];grind
  | cons i l ih =>
    obtain ⟨n,h,c⟩ := ok i List.mem_cons_self
    have p := prob nd n h b
    rw [c] at p
    have q := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    change _*sumAt b t (fun s => yes (f i⊆s) + total l (fun j => yes (f j⊆s)))=(l.length+1)*_
    rw [sum_plus _ _ (fun s => yes (f i⊆s)) (fun s => total l (fun j => yes (f j⊆s))),
      Nat.mul_add,p,q]; grind

end
end Array101.Rail
#print axioms Array101.Rail.expected