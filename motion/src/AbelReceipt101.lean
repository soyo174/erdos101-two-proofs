import AbelStar101
import AbelCover101
namespace Array101.Abel.Monochrome
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}


variable {t' : List E} {P Q : E → V → Prop} {T : E → I}

def rectangle (t : List E) (P Q : E → V → Prop) (s : List V) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, ∀ u ∈ s, ∀ v ∈ s, P i u → Q i v → P j u → Q j v → i = j

theorem ticket (nd : t.Nodup) (h : rectangle t P Q s) :
    total t (fun i => count s (P i)*count s (Q i)) ≤ s.length^2 := by
  have cap : ∀ x ∈ s, ∀ y ∈ s, 1 * count t (fun i => P i x ∧ Q i y) ≤ 1 := by
    intro x hx y hy
    rw [Nat.one_mul]
    let b := select t (fun i => P i x ∧ Q i y)
    by_cases g : ∃ i, i ∈ b
    · obtain ⟨i,hi⟩ := g
      have f : b.Nodup := List.filter_sublist.nodup nd
      have sub : b ⊆ [i] := by
        intro j hj
        obtain ⟨u,v,w⟩ := selected.mp hj
        obtain ⟨a,c,k⟩ := selected.mp hi
        exact List.mem_singleton.mpr (h _ u _ a _ hx _ hy v w c k)
      exact f.length_le_of_subset sub
    have eq : b = [] := by
      cases e : b with
      | nil => rfl
      | cons i l => exact (g ⟨i,e.symm ▸ (List.mem_cons_self (a:=i) (l:=l))⟩).elim
    change b.length ≤ 1
    simp [eq]
  simpa only [Nat.one_mul,Nat.mul_one] using mass_le s t P Q 1 1 cap

def pile (t : List E) (T : E → I) (i : E) :=
  select t (fun e => T e = T i)

theorem covered (cover : ∀ e ∈ t, ∃ i ∈ t', T e = T i) :
    t.length ≤ total t' (fun i => (pile t T i).length) := by
  have eq : total t' (fun i => (pile t T i).length) =
      total t (fun e => count t' (fun i => T e = T i)) := by
    unfold pile
    change total t' (fun i => count t (fun e => T e = T i)) = _
    simp only [count_total]
    rw [total_flip]
  rw [eq]
  have pos := total_mono t (f:=fun _ => 1) (g:=fun e => count t' (fun i => T e = T i))
    (fun e he => by
      obtain ⟨i,m,f⟩ := cover _ he
      have q := (selected (P:=fun j => T e = T j)).mpr ⟨m,f⟩
      exact List.length_pos_of_mem q)
  simpa only [total_flat,Nat.mul_one] using pos

theorem choose {A B C D : E → V → Prop} (nd : t'.Nodup)
    (ab : rectangle t' A B s) (bc : rectangle t' B C s) (cd : rectangle t' C D s)
    (cover : ∀ e ∈ t, ∃ i ∈ t', T e = T i)
    (dense : s.length^2 ≤ d*t.length) (few : 2*d*k*t'.length < s.length^2) :
    ∃ i ∈ t', k < (pile t T i).length ∧
    count s (A i)*count s (B i)+count s (B i)*count s (C i)+count s (C i)*count s (D i)
        < 6*d*(pile t T i).length := by
  let q := fun i => count s (A i)*count s (B i) + count s (B i)*count s (C i) +
    count s (C i)*count s (D i)
  apply Classical.byContradiction
  intro bad
  have low : 6*s.length^2 ≤ 6*d * total t' (fun i => (pile t T i).length) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans dense (Nat.mul_le_mul_left _ (covered cover)))
  have mid : 6*d * total t' (fun i => (pile t T i).length) ≤
      total t' (fun i => q i + 6*d*k) := by
    rw [← total_const]
    apply total_mono
    intro i hi
    rcases Nat.lt_or_ge k (pile t T i).length with h|h
    · exact Nat.le_trans (Nat.le_of_not_gt (fun w => bad ⟨i,hi,h,w⟩)) (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)
  unfold q at mid
  simp only [total_plus,total_flat] at mid
  have a := ticket nd ab
  have b := ticket nd bc
  have c := ticket nd cd
  have rew : t'.length*(6*d*k) = 3*(2*d*k*t'.length) := by
    rw [Nat.mul_comm t'.length,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
  rw [rew] at mid
  omega

theorem middle {a b c e j : Nat} (hn : 0 < e)
    (ac : e ≤ a*c) (ab : a*b ≤ j*e) (bc : b*c ≤ j*e) : b^2 ≤ j^2*e := by
  apply Nat.le_of_mul_le_mul_right _ hn
  have mid := Nat.mul_le_mul ab bc
  have eq : (a*b)*(b*c)=b^2*(a*c) := by rw [Nat.pow_two]; ac_rfl
  have eq' : j*e*(j*e)=j^2*e*e := by rw [Nat.pow_two]; ac_rfl
  rw [eq,eq'] at mid
  exact Nat.le_trans (Nat.mul_le_mul_left _ ac) mid

theorem endcap {a b c e j : Nat} (hn : 0 < e)
    (bc : e ≤ b*c) (ab : a*b ≤ j*e) : a ≤ j*c := by
  have p := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le hn bc)
  apply Nat.le_of_mul_le_mul_right _ p
  exact Nat.le_trans ab (by rw [Nat.mul_assoc,Nat.mul_comm c];exact Nat.mul_le_mul_left _ bc)

theorem weight {a b c d e j : Nat} (hn : 0 < e) (pj : 0 < j)
    (ac : e ≤ a*c) (bd : e ≤ b*d) (bc : e ≤ b*c)
    (charge : a*b+b*c+c*d < j*e) : (a+b+c+d)^2 ≤ 16*(j^2)^2*e := by
  have ab : a*b ≤ j*e := by omega
  have bc' : b*c ≤ j*e := by omega
  have cd : c*d ≤ j*e := by omega
  have pb := middle hn ac ab bc'
  have pc := middle hn bd bc' cd
  have pa := endcap hn bc ab
  have pd := endcap (b:=c) (c:=b) (a:=d) hn
    (by rw [Nat.mul_comm];exact bc) (by rw [Nat.mul_comm d];exact cd)
  let v := max b c
  have vv : v^2 ≤ j^2*e := by
    rcases Nat.le_total b c with h|h
    · rwa [show v=c from Nat.max_eq_right h]
    · rwa [show v=b from Nat.max_eq_left h]
  have hi : a+b+c+d ≤ 4*(j*v) := by
    have bv : b ≤ v := Nat.le_max_left _ _
    have cv : c ≤ v := Nat.le_max_right _ _
    have := Nat.le_mul_of_pos_left v pj
    have := Nat.mul_le_mul_left j bv
    have := Nat.mul_le_mul_left j cv
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left hi 2) (by
    rw [Nat.mul_pow,Nat.mul_pow,show 4^2=16 from rfl,Nat.pow_two (j^2),Nat.mul_assoc,
      Nat.mul_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ vv))

end
end Array101.Abel.Monochrome
#print axioms Array101.Abel.Monochrome.choose
#print axioms Array101.Abel.Monochrome.weight