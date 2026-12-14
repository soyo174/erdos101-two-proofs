import AbelSeeds101
/-! Cleaning a dense bipartite table and finding a short-path hub. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol
variable {S U : List I} {T : List J} {R : I → J → Prop} {d : Nat}

theorem selected {i : I} {P : I → Prop} :
    i ∈ select S P ↔ i ∈ S ∧ P i :=
  ⟨select_in,fun h => List.mem_filter.mpr ⟨h.1,_root_.decide_eq_true h.2⟩⟩

theorem cntSplit (S : List I) (P : I → Prop) :
    count S P + count S (fun i => ¬P i) = S.length := by
  rw [count_total,count_total,← total_plus]
  have eq : (fun i => yes (P i) + yes (¬P i)) = fun _ => 1 := by
    funext i; by_cases h : P i <;> simp [yes,h]
  rw [eq,total_flat,Nat.mul_one]

theorem sumPart (S : List I) (P : I → Prop) (f : I → Nat) :
    total (select S P) f + total (select S (fun i => ¬P i)) f = total S f := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    by_cases h : P i <;> simp [total,select,h] at * <;> omega

theorem cntCap (S : List I) (P : I → Prop) : count S P ≤ S.length :=
  List.filter_sublist.length_le

theorem flip (S : List I) (T : List J) (R : I → J → Prop) :
    total S (fun i => count T (R i)) = total T (fun j => count S fun i => R i j) := by
  simp only [count_total]; exact total_flip _ _ (fun i j => yes (R i j))

def mass (S : List I) (T : List J) (R : I → J → Prop) :=
  total S fun i => count T (R i)

def keep (S : List I) (T : List J) (R : I → J → Prop) (n d : Nat) :=
  select S fun i => n ≤ d * count T (R i)

theorem trim (small : S.length ≤ n) (sml : T.length ≤ n) (np : 0 < n)
    (dense : n*n ≤ d*mass S T R) :
    n*n ≤ 2*d * mass (keep S T R n (2*d)) T R ∧
    n ≤ 2*d * (keep S T R n (2*d)).length := by
  let P := fun i => n ≤ 2*d * count T (R i)
  let L := select S (fun i => ¬P i)
  have bound : 2*d * mass L T R ≤ n*n := by
    unfold mass
    rw [← total_const]
    apply Nat.le_trans _ (Nat.mul_le_mul_right n (Nat.le_trans (cntCap S (fun i => ¬P i)) small))
    apply total_le
    intro i hi
    exact Nat.le_of_lt (Nat.lt_of_not_ge (select_in hi).2)
  have part : mass (keep S T R n (2*d)) T R + mass L T R = mass S T R :=
    sumPart S P (fun i => count T (R i))
  have high : n*n ≤ 2*d * mass (keep S T R n (2*d)) T R := by
    rw [← part,Nat.mul_add] at dense
    rw [Nat.mul_assoc] at bound ⊢
    omega
  refine ⟨high,Nat.le_of_mul_le_mul_right ?_ np⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans high (Nat.mul_le_mul_left _ (total_le _ _ n
    (fun i _ => Nat.le_trans (cntCap T (R i)) sml)))

theorem table (S : List I) (T : List J) (R : I → J → Prop) :
    mass S T R = count (box S T) (fun z => R z.1 z.2) := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    change count T (R a) + mass S T R =
      count ((T.map fun j => (a,j)) ++ box S T) (fun z => R z.1 z.2)
    rw [ih]
    simp [count,List.filter_map,Function.comp_def]

def fan (S : List I) (R : I → J → Prop) (y : J) := select S (fun x => R x y)

def common (T : List J) (R : I → J → Prop) (x u : I) :=
  select T (fun y => R x y ∧ R u y)

def bad (T : List J) (R : I → J → Prop) (n d : Nat) (x u : I) :=
  d * (common T R x u).length < n

theorem starSum (S : List I) (T : List J) (R : I → J → Prop) (P : I → I → Prop) :
    total T (fun y => mass (fan S R y) (fan S R y) P) =
      total S (fun x => total S (fun u => if P x u then (common T R x u).length else 0)) := by
  have e (y : J) : mass (fan S R y) (fan S R y) P =
      total S (fun x => total S (fun u => yes (R x y ∧ R u y ∧ P x u))) := by
    have masked (l : List I) (a : I → Prop) (f : I → Nat) :
        total (select l a) f = total l (fun i => if a i then f i else 0) := by
      induction l with
      | nil => rfl
      | cons z l ih =>
        by_cases h : a z <;> simp [total,select,h] at * <;> assumption
    unfold mass fan
    rw [masked]
    apply congrArg (total S)
    funext x
    rw [count_total,masked]
    by_cases rx : R x y
    · rw [if_pos rx]; apply congrArg (total S)
      funext u
      by_cases ru : R u y <;> simp [rx,ru,yes]
    simp [rx,yes,total_flat]
  simp only [e]
  rw [total_flip T S (fun y x => total S fun u => yes (R x y ∧ R u y ∧ P x u))]
  apply congrArg (total S)
  funext x
  rw [total_flip T S (fun y u => yes (R x y ∧ R u y ∧ P x u))]
  apply congrArg (total S)
  funext u
  by_cases h : P x u
  · simp only [h,and_true,if_true,← count_total]
    rfl
  simp [h,yes,total_flat]

theorem starBound (S : List I) (T : List J) (R : I → J → Prop) (n d : Nat) :
    d * total T (fun y => mass (fan S R y) (fan S R y) (bad T R n d)) ≤
      S.length * (S.length*n) := by
  rw [starSum,← total_const]
  apply total_le
  intro x _
  rw [← total_const]
  apply total_le
  intro u _
  split
  · exact Nat.le_of_lt (by assumption)
  rw [Nat.mul_zero]; exact Nat.zero_le _

theorem least {l : List J} (f : J → Nat) (pos : 0 < l.length) :
    ∃ j ∈ l, l.length * f j ≤ total l f := by
  have h : ∃ j ∈ l, ∀ i ∈ l, f j ≤ f i := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      by_cases emp : l = []
      · subst l; exact ⟨a,by simp,by simp⟩
      obtain ⟨b,hb,m⟩ := ih (List.length_pos_iff.mpr emp)
      by_cases ab : f b ≤ f a
      · exact ⟨b,by simp [hb],fun j hj => by
          rcases List.mem_cons.mp hj with rfl|e
          · exact ab
          exact m j e⟩
      exact ⟨a,by simp,fun j hj => by
        rcases List.mem_cons.mp hj with rfl|e
        · exact Nat.le_refl _
        have := m j e; omega⟩
  obtain ⟨j,hj,sm⟩ := h
  exact ⟨j,hj,by rw [← total_flat]; exact total_mono _ sm⟩

def commonFee (k : Nat) := 16*k*k*k

theorem hub (small : S.length ≤ n) (sml : T.length ≤ n) (np : 0 < n)
    (dense : n*n ≤ d*mass S T R) :
    ∃ W : List I, W.Sublist S ∧ n ≤ (2*(2*d))*W.length ∧
      (∀ x ∈ W, n ≤ 2*d*count T (R x)) ∧
      16*mass W W (bad T R n (commonFee (2*(2*d)))) ≤ W.length*W.length := by
  let k := 2*(2*d)
  let A := keep S T R n (2*d)
  let B := keep T A (fun y x => R x y) n k
  let fee := fun y => mass (fan A R y) (fan A R y) (bad T R n (commonFee k))
  have cut : A.Sublist S := List.filter_sublist
  have a := Nat.le_trans cut.length_le small
  have hi : n*n ≤ 2*d * mass T A (fun y x => R x y) := by
    rw [mass,flip]
    exact (trim small sml np dense).1
  have enough : n ≤ k*B.length := (trim sml a np hi).2
  obtain ⟨y,hy,cheap⟩ := least fee
    (show 0 < B.length from Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np enough))
  have hy' : n ≤ k*(fan A R y).length := (select_in hy).2
  have bound : commonFee k * (B.length * fee y) ≤ n*(n*n) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans cheap
      (total_sub (show B.Sublist T from List.filter_sublist) fee)))
      (Nat.le_trans (starBound A T R n (commonFee k))
        (Nat.mul_le_mul a (Nat.mul_le_mul_right _ a)))
  have sub : (fan A R y).Sublist A := List.filter_sublist
  refine ⟨_,sub.trans cut,hy',fun x hx => (select_in (sub.subset hx)).2,?_⟩
  change 16*fee y ≤ (fan A R y).length * (fan A R y).length
  have s := Nat.mul_le_mul enough (Nat.mul_le_mul hy' hy')
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le np enough)) (Nat.mul_pos
      (Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le np enough)) (Nat.mul_pos
        (Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le np enough))
        (Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le np enough)))))
  unfold commonFee at bound
  grind

end
end Array101.Abel

#print axioms Array101.Abel.starBound
#print axioms Array101.Abel.hub