import AbelStack101

/-! Dense partial addition ⇒ linear-size difference and sum containers.
All pair counts are ordered; fixed witnesses suffice for injectivity. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol
variable {S U : List I} {T : List J} {R : I → J → Prop} {d : Nat}

variable {W : List G} {P : G → G → Prop}

def diffFee (k d : Nat) := 2*k*d*d

private theorem divideThree {p i j h b e : Nat} (np : 0 < n)
    (u : n ≤ k*b) (f : p*b ≤ 2*i) (g : i*n ≤ d*j) (z : j*n ≤ d*h)
    (top : h ≤ e * e) (ec : e ≤ n*n) : p ≤ diffFee k d*n := by
  have a := Nat.mul_le_mul_left p u
  have c := Nat.mul_le_mul_left k f
  have b₁ : p*n ≤ (2*k)*i := by grind
  have b₂ : p*n*n ≤ (2*k*d)*j := by
    have x := Nat.mul_le_mul_right n b₁
    have y := Nat.mul_le_mul_left (2*k) g
    grind
  have b₃ : p*n*n*n ≤ diffFee k d*h := by
    have x := Nat.mul_le_mul_right n b₂
    have y := Nat.mul_le_mul_left (2*k*d) z
    unfold diffFee
    grind
  have cap := Nat.le_trans top (Nat.mul_le_mul ec ec)
  have bill := Nat.le_trans b₃ (Nat.mul_le_mul_left (diffFee k d) cap)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos np np) np)
  grind

theorem diffBound (nd : W.Nodup) (bd : B.Nodup) (size : n ≤ k*W.length) (np : 0 < n)
    (cap : C.length ≤ n) (support : ∀ x ∈ W, ∀ b ∈ B, P x b → x+b ∈ C) :
    (diff (rim W (bad B P n d)) (rim W (bad B P n d))).length ≤ diffFee k d*n := by
  let R := bad B P n d
  let U := rim W R
  let D := diff U U
  obtain ⟨w,ok⟩ := canon U U (fun a b => a-b)
  have spec : ∀ z ∈ D, (w z).1 ∈ U ∧ (w z).2 ∈ U ∧ (w z).1-(w z).2=z :=
    fun z hz => ok z (mem_diff.mp hz)
  let L := tags D (fun z => bridge W R (w z).1 (w z).2)
  let M := tags L (fun e => common B P (w e.1).1 e.2)
  let T := tags M (fun f => common B P (w f.1.1).2 f.1.2)
  have first : D.length*W.length ≤ 2*L.length :=
    tagsRich (fun z hz => bridgeRich (spec _ hz).1 (spec _ hz).2.1)
  have second : L.length*n ≤ d*M.length := by
    apply tagsRich
    intro e he
    exact Nat.le_of_not_lt (select_in (tagged.mp he).2).2.1
  have third : M.length*n ≤ d*T.length := by
    apply tagsRich
    intro e he
    exact Nat.le_of_not_lt (select_in (tagged.mp (tagged.mp he).1).2).2.2
  have ln : L.Nodup := tagsClean (cleanDiff _ _) (fun _ _ => List.filter_sublist.nodup nd)
  have mn : M.Nodup := tagsClean ln (fun _ _ => List.filter_sublist.nodup bd)
  have tn : T.Nodup := tagsClean mn (fun _ _ => List.filter_sublist.nodup bd)
  let pay := fun z : ((G × G) × G) × G =>
    (((w z.1.1.1).1 + z.1.2, z.1.1.2+z.1.2),(z.1.1.2+z.2,(w z.1.1.1).2+z.2))
  have e : (box C C).length ≤ n*n := by rw [box_length]; exact Nat.mul_le_mul cap cap
  apply divideThree np size first second third _ e
  rw [← box_length]
  apply charge (f:=pay) tn
  · intro z hz
    obtain ⟨a,b⟩ := tagged.mp hz
    obtain ⟨c,l⟩ := tagged.mp a
    obtain ⟨d1,d2⟩ := tagged.mp c
    obtain ⟨u,v,_⟩ := spec _ d1
    obtain ⟨y'1,y'2,y'3⟩ := select_in l
    obtain ⟨z'1,z'2,z'3⟩ := select_in b
    have gen := (select_in d2).1
    exact mem_box.mpr ⟨mem_box.mpr ⟨support _ (select_in u).1 _ y'1 y'2,
      support _ gen _ y'1 y'3⟩,mem_box.mpr ⟨support _ gen _ z'1 z'3,
        support _ (select_in v).1 _ z'1 z'2⟩⟩
  · intro z hz y hy eq
    have l := (spec _ (tagged.mp (tagged.mp (tagged.mp hz).1).1).1).2.2
    have r := (spec _ (tagged.mp (tagged.mp (tagged.mp hy).1).1).1).2.2
    simp only [pay,Prod.mk.injEq] at eq
    have a : z.1.1.1 = y.1.1.1 := by grind
    have b : z.1.2 = y.1.2 := by grind
    have c : z.1.1.2 = y.1.1.2 := by grind
    exact Prod.ext (Prod.ext (Prod.ext a c) b) (by grind)

theorem sumBound (nd : A.Nodup) (size : ∀ b ∈ B, n ≤ d * (fan A P b).length)
    (np : 0 < n) (cap : C.length ≤ n)
    (support : ∀ x ∈ A, ∀ b ∈ B, P x b → x+b ∈ C) :
    (plus A B).length ≤ d*(diff A A).length := by
  obtain ⟨w,ok⟩ := canon A B (fun x y => x+y)
  have spec : ∀ z ∈ plus A B, (w z).1 ∈ A ∧ (w z).2 ∈ B ∧ (w z).1+(w z).2=z :=
    fun z hz => ok z (mem_plus.mp hz)
  let M := tags (plus A B) (fun z => fan A P (w z).2)
  have paid : (plus A B).length*n ≤ d*M.length :=
    tagsRich (fun z hz => size _ (spec z hz).2.1)
  have mn : M.Nodup := tagsClean (cleanPlus _ _) (fun _ _ => List.filter_sublist.nodup nd)
  have cover : M.length ≤ (box (diff A A) C).length := by
    apply charge (f:=fun z : G × G => ((w z.1).1-z.2,z.2+(w z.1).2)) mn
    · intro z hz
      obtain ⟨t,l⟩ := tagged.mp hz
      obtain ⟨x,y,_⟩ := spec z.1 t
      obtain ⟨u,v⟩ := select_in l
      exact mem_box.mpr ⟨mem_diff.mpr ⟨_,x,_,u,rfl⟩,support _ u _ y v⟩
    · intro z hz y hy eq
      have a := (spec _ (tagged.mp hz).1).2.2
      have b := (spec _ (tagged.mp hy).1).2.2
      simp only [Prod.mk.injEq] at eq
      have h : z.1 = y.1 := by grind
      exact Prod.ext h (by grind)
  rw [box_length] at cover
  apply Nat.le_of_mul_le_mul_right _ np
  rw [Nat.mul_assoc]
  exact Nat.le_trans paid (Nat.mul_le_mul_left d
    (Nat.le_trans cover (Nat.mul_le_mul_left _ cap)))

end
end Array101.Abel

#print axioms Array101.Abel.diffBound
#print axioms Array101.Abel.sumBound