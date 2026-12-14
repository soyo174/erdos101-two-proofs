import AbelDifference101

/-! All combinatorial constants are uniform in the ambient group and
coded table. In particular the HJ certificate is fixed before n. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol
variable {S U : List I} {T : List J} {R : I → J → Prop} {d : Nat}

variable {P : G → G → Prop} {m : Nat}

def frontier (d : Nat) := 2*(2*d)
def diam (d : Nat) := diffFee (frontier d) (commonFee (frontier d))
def price (d : Nat) := 2*((2*d)*(2*frontier d))
def slope (d : Nat) := ((1 + diam d + price d * diam d)*(2*frontier d)+1)+diam d

theorem zoneBound (ca : A.length ≤ n) (np : 0 < n)
    (sz : n ≤ 2*frontier d*A.length)
    (di : (diff A A).length ≤ diam d*n)
    (su : (plus A B).length ≤ price d*(diff A A).length) :
    ∃ Q : List G, 0 ∈ Q ∧ (∀ a ∈ A, -a ∈ Q) ∧ B ⊆ Q ∧
      (plus A Q).length < slope d * A.length := by
  let Q := 0::(A.map (fun a => -a) ++ B)
  have cover : plus A Q ⊆ A ++ diff A A ++ plus A B := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_plus.mp hz
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [add_zero]; exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hx)))
    rcases List.mem_append.mp hy with e|e
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (mem_diff.mpr ⟨_,hx,_,ha,sub_eq_add_neg _ _⟩))))
    exact List.mem_append.mpr (.inr (mem_plus.mpr ⟨_,hx,_,e,rfl⟩))
  refine ⟨Q,by simp [Q],fun a ha =>
    List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,ha,rfl⟩))),
    fun _ h => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h)),?_⟩
  have u := (cleanPlus _ _).length_le_of_subset cover
  rw [List.length_append,List.length_append] at u
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np sz)
  have cap := Nat.le_trans su (Nat.mul_le_mul_left _ di)
  have fee := Nat.mul_le_mul_left (1 + diam d + price d*diam d) sz
  unfold slope
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  grind

structure Zone (n d k : Nat) (P : G → G → Prop) (A B Q : List G) (F : List (G×G)) : Prop where
  pos : 0 ∈ Q
  neg : ∀ x ∈ A, -x ∈ Q
  keep : B ⊆ Q
  na : A.Nodup
  nd : F.Nodup
  loc : F ⊆ box A B
  tiny : (plus A Q).length < k*A.length
  short : A.length ≤ n
  wide : n ≤ d*A.length
  dist : (diff A A).length ≤ k*n
  dense : n*n ≤ d*F.length
  real : ∀ e ∈ F, P e.1 e.2

theorem tame (na : A.Nodup) (nb : B.Nodup)
    (ca : A.length ≤ n) (cb : B.length ≤ n) (cc : C.length ≤ n)
    (np : 0 < n) (pd : 0 < d) (support : ∀ a ∈ A, ∀ b ∈ B, P a b → a+b ∈ C)
    (dense : n*n ≤ d*mass A B P) :
    ∃ X Y Q F, Zone n (price d) (slope d) P X Y Q F := by
  obtain ⟨W,sub,size,hi,thin⟩ := hub ca cb np dense
  let k := frontier d
  let u := commonFee k
  let X := rim W (bad B P n u)
  have nw := sub.nodup na
  have sx : X.Sublist W := List.filter_sublist
  have nx := sx.nodup nw
  have cx := Nat.le_trans (sx.trans sub).length_le ca
  have bound : n ≤ k*W.length := size
  have wr : W.length ≤ 2*X.length :=
    rimRich (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np bound)) thin
  have sz : n ≤ 2*k*X.length := by
    rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.le_trans bound (Nat.mul_le_mul_left _ wr)
  have many : n*n ≤ (2*d)*(2*k)*mass X B P := by
    have est : X.length*n ≤ 2*d*mass X B P := by
      rw [← total_flat,mass,← total_const]
      exact total_mono _ fun i hx => hi _ (sx.subset hx)
    have b := Nat.mul_le_mul_right n sz
    have m := Nat.mul_le_mul_left (2*k) est
    grind
  let Y := keep B X (fun b a => P a b) n (price d)
  have hY : Y.Sublist B := List.filter_sublist
  have rev : n*n ≤ (2*d)*(2*k)*mass B X (fun b a => P a b) := by rw [mass,flip]; exact many
  have enough : n*n ≤ price d * mass X Y P := by
    rw [mass,flip]
    exact (trim cb cx np rev).1
  have di : (diff X X).length ≤ diam d * n :=
    diffBound nw nb bound np cc (fun _ h => support _ (sub.subset h))
  have su : (plus X Y).length ≤ price d * (diff X X).length :=
    sumBound (P:=P) nx (fun _ h => (select_in h).2) np cc
      (fun _ ha _ hb => support _ ((sx.trans sub).subset ha) _ (hY.subset hb))
  obtain ⟨Q,b,neg,inc,fee⟩ := zoneBound cx np sz di su
  let F := select (box X Y) fun z => P z.1 z.2
  refine ⟨X,Y,Q,F,b,neg,inc,nx,List.filter_sublist.nodup (cleanBox nx (hY.nodup nb)),
    List.filter_sublist.subset,fee,cx,?_,?_,?_,fun _ he => (select_in he).2⟩
  · apply Nat.le_trans sz
    apply Nat.mul_le_mul_right
    change 2*k ≤ 2*((2*d)*(2*k))
    have z := Nat.mul_le_mul_right (2*k) pd
    grind
  · exact Nat.le_trans di (Nat.mul_le_mul_right _ (by unfold slope; omega))
  · rw [table] at enough
    exact enough

theorem gridFromDensity (hj : HJ m (2*cost (slope d) (price d) m))
    (na : A.Nodup) (nb : B.Nodup)
    (ca : A.length ≤ n) (cb : B.length ≤ n) (cc : C.length ≤ n)
    (pd : 0 < d) (support : ∀ a ∈ A, ∀ b ∈ B, P a b → a+b ∈ C)
    (dense : n*n ≤ d*mass A B P)
    (big : threshold (slope d) hj.coords.length (price d) 1 < n) :
    ∃ (h : G) (W : List (G × G)), h ≠ 0 ∧ W.Nodup ∧ n*n ≤ (2*hj.patterns.length*price d)*W.length ∧
      ∀ z ∈ W, ∀ i j : Nat, i ≤ m → j ≤ m → P (z.1+i • h) (z.2+j • h) := by
  obtain ⟨X,Y,Q,F,Z⟩ := tame na nb ca cb cc (by omega) pd support dense
  have kp : 0 < slope d := by unfold slope; omega
  have dp : 0 < price d := by
    have a : 0 < frontier d := by unfold frontier; omega
    unfold price
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h,W,s,w⟩ := seeds hj kp dp Z.pos Z.neg Z.keep Z.na Z.nd Z.loc
    Z.tiny Z.short Z.wide Z.dist Z.dense big
  exact ⟨h,W,s.nonzero,s.clean,w,fun z hz i j hi hj =>
    Z.real _ (s.good z hz i j hi hj)⟩

end
end Array101.Abel

#print axioms Array101.Abel.tame
#print axioms Array101.Abel.gridFromDensity