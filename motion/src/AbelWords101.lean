import AbelCube101

/-! Simultaneous word shifts use a binary cube with no zero subsum. A
0..K-valued word is the sum of K indicators, so the requisite container
has size at most D^(2K+2) n, irrespective of word dimension. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

variable {P : List (I × G)} {m : Nat}

def weight (W : List (I × G)) (w : I → Nat) : G :=
  (W.map (fun z => w z.1 • z.2)).sum

def bits (W : List (I × G)) (f : I → Bool) :=
  (W.filter (fun z => f z.1)).map Prod.snd

omit [IntModule G] in
theorem bits_sub (W : List (I × G)) (f : I → Bool) :
    (bits W f).Sublist (W.map Prod.snd) := List.Sublist.map _ List.filter_sublist

theorem lower (W : List (I × G)) (w : I → Nat) :
    weight W w = (bits W (fun i => decide (0 < w i))).sum +
      weight W (fun i => w i-1) := by
  induction W with
  | nil => simp [weight,bits,add_zero]
  | cons z l ih =>
    rw [show weight (z::l) w = w z.1 • z.2 + weight l w from rfl,ih]
    by_cases e : 0 < w z.1
    · have reduce : w z.1 • z.2 = (w z.1 - 1) • z.2 + z.2 := by
        rw [← add_one_nsmul,Nat.sub_add_cancel e]
      rw [reduce]
      simp only [weight,bits,List.map_cons,List.filter_cons,e,decide_true,if_true,List.sum_cons]
      grind
    · have zero : w z.1 = 0 := by omega
      simp [weight,bits,zero,zero_nsmul,zero_add]

theorem baseIn (b : 0 ∈ C) (neg : ∀ a ∈ A, -a ∈ C) (inc : B ⊆ C)
    (pA : p ∈ A ∨ p ∈ B) : p ∈ diff (times C 1) (times C 1) := by
  have step : C ⊆ times C 1 :=
    fun x hx => mem_plus.mpr ⟨x,hx,0,by simp [times],add_zero _⟩
  rcases pA with h|h
  · exact mem_diff.mpr ⟨0,step b,-p,step (neg _ h),by grind⟩
  exact mem_diff.mpr ⟨p,step (inc h),0,step b,by grind⟩

def basin (C : List G) (m : Nat) := diff (times C (m+1)) (times C (m+1))

theorem translate (b : 0 ∈ C) (neg : ∀ a ∈ A, -a ∈ C) (inc : B ⊆ C)
    (pA : p ∈ A ∨ p ∈ B) (cube : Cube A [0] (P.map Prod.snd) q)
    (w : I → Nat) (ok : ∀ i, w i ≤ m) :
    p - weight P w ∈ basin C m := by
  induction m generalizing w with
  | zero =>
    have z : w = fun _ => 0 := by funext i; have := ok i; omega
    have nilW : weight P (fun _ => 0) = 0 := by
      clear cube
      induction P with
      | nil => rfl
      | cons i l ih =>
        unfold weight at ih ⊢
        rw [List.map_cons,List.sum_cons,ih]
        simp [zero_nsmul,zero_add]
    rw [z,nilW,show p-0=p by grind]
    exact baseIn b neg inc pA
  | succ m ih =>
    let U := bits P (fun i => decide (0 < w i))
    have q0 : -q ∈ C := by
      apply neg
      have eq := cube.ins [] (List.nil_sublist _)
      rwa [List.sum_nil,add_zero] at eq
    have q1 : -(q + U.sum) ∈ C := neg _ (cube.ins _ (bits_sub _ _))
    obtain ⟨a,ha,v,hv,eq⟩ := mem_diff.mp (ih (fun i => w i-1) (fun i => by have := ok i; omega))
    refine mem_diff.mpr ⟨_,mem_plus.mpr ⟨_,q1,_,ha,rfl⟩,
      _,mem_plus.mpr ⟨_,q0,_,hv,rfl⟩,?_⟩
    rw [lower]
    unfold U
    grind

abbrev Letter (m : Nat) := Fin (m+1) × Fin (m+1)
abbrev Pattern (I : Type) (m : Nat) := I → Option (Letter m)
def fill (l : Pattern I m) (a : Letter m) : I → Letter m := fun i => (l i).getD a
def wild (l : Pattern I m) (i : I) : Bool := (l i).isNone

theorem proper {l : Pattern I m} {u : List I} (full : ∀ i, i ∈ u)
    (len : P.map Prod.fst = u) (cube : Cube A [0] (P.map Prod.snd) q)
    (valid : ∃ i, l i = none) : (bits P (wild l)).sum ≠ 0 := by
  intro eq
  refine cube.safe _ (bits_sub P (wild l)) ?_ (by simp [eq])
  obtain ⟨i,hi⟩ := valid
  have inside := full i
  rw [← len] at inside
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inside
  have witness : z.2 ∈ bits P (wild l) :=
    List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [wild,hi]⟩,rfl⟩
  intro empty
  rw [empty] at witness
  contradiction

theorem split (P : List (I × G)) (l : Pattern I m) (r : Letter m → Nat)
    (a : Letter m) :
    weight P (fun i => r (fill l a i)) =
      weight P (fun i => (l i).elim 0 r) + r a • (bits P (wild l)).sum := by
  induction P with
  | nil => simp [weight,bits,nsmul_zero,add_zero]
  | cons z P ih =>
    rw [show weight (z::P) (fun i => r (fill l a i)) =
      r (fill l a z.1) • z.2 + weight P (fun i => r (fill l a i)) from rfl,ih]
    cases e : l z.1 <;>
      simp only [weight,bits,wild,fill,List.map_cons,List.filter_cons,e,Option.isNone_none,
        Option.isNone_some,Option.elim_none,Option.elim_some,Option.getD_none,
        Option.getD_some,List.sum_cons,Bool.false_eq_true,if_false,if_true,zero_nsmul,nsmul_add] <;>
      grind

end
end Array101.Abel

#print axioms Array101.Abel.translate
#print axioms Array101.Abel.proper
#print axioms Array101.Abel.split