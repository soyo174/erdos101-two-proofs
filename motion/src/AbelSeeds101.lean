import AbelDensity101

/-! Uniform same-step synchronized grids. Density-HJ is requested
before n, using only the parameters d,k,m, and does not depend on the
ambient group. Every cell and every anchor are drawn from F itself. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol
variable {P : List (I × G)} {F : List (G × G)} {d m : Nat}

def side (k m : Nat) := k^((m+1)+(m+1))
def cost (k d m : Nat) := (side k m)^2*d
def rect (P : List (I × G)) (F : List (G × G)) (j : G × G)
    (w : I → Letter m) :=
  (j.1 + weight P (fun i => (w i).1.val), j.2 + weight P (fun i => (w i).2.val)) ∈ F

theorem spread (b : 0 ∈ C) (neg : ∀ a ∈ A, -a ∈ C) (inc : B ⊆ C)
    (cube : Cube A [0] (P.map Prod.snd) q)
    (nd : F.Nodup) (inside : F ⊆ box A B) (w : I → Letter m) :
    F.length ≤ count (box (basin C m) (basin C m)) (fun j => rect P F j w) := by
  let s := weight P (fun i => (w i).1.val)
  let t := weight P (fun i => (w i).2.val)
  apply charge (f:=fun j : G × G => (j.1-s,j.2-t)) nd
  · intro j hj
    obtain ⟨pA,pB⟩ := mem_box.mp (inside hj)
    apply List.mem_filter.mpr
    refine ⟨mem_box.mpr ⟨translate b neg inc (.inl pA) cube _
      (fun i => Nat.le_of_lt_succ (w i).1.isLt),
      translate b neg inc (.inr pB) cube _ (fun i => Nat.le_of_lt_succ (w i).2.isLt)⟩,?_⟩
    apply _root_.decide_eq_true
    change (j.1-s+s,j.2-t+t) ∈ F
    rw [show j.1-s+s=j.1 by grind,show j.2-t+t=j.2 by grind]
    exact hj
  · intro i _ j _ eq
    simp only [Prod.mk.injEq] at eq
    apply Prod.ext <;> grind

def first (l : Pattern I m) (P : List (I × G)) (j : G × G) :=
  (j.1 + weight P (fun i => (l i).elim 0 (fun a => a.1.val)),
   j.2 + weight P (fun i => (l i).elim 0 (fun a => a.2.val)))

def Ready (F : List (G × G)) (m : Nat) (h : G) (z : G × G) :=
  ∀ i j : Nat, i ≤ m → j ≤ m → (z.1 + i • h,z.2 + j • h) ∈ F

theorem Ready.base {z : G × G} (ok : Ready F m h z) : z ∈ F := by
  simpa only [zero_nsmul,add_zero] using ok 0 0 (Nat.zero_le _) (Nat.zero_le _)

theorem witnessReady {l : Pattern I m} {j : G × G}
    (ok : ∀ a, rect P F j (fill l a)) :
    Ready F m (bits P (wild l)).sum (first l P j) := by
  intro i u hi hu
  let a : Letter m := (⟨i,by omega⟩,⟨u,by omega⟩)
  have x := ok a
  unfold rect at x
  rw [split P l (fun a => a.1.val) a, split P l (fun a => a.2.val) a,
    ← add_assoc, ← add_assoc] at x
  exact x

structure Seeds (F : List (G × G)) (m : Nat) (h : G) (W : List (G × G)) : Prop where
  nonzero : h ≠ 0
  clean : W.Nodup
  good : ∀ z ∈ W, Ready F m h z

theorem seeds (hj : HJ m (2*cost k d m))
    (pk : 0 < k) (pd : 0 < d) (b : 0 ∈ C) (neg : ∀ a ∈ A, -a ∈ C)
    (inc : B ⊆ C) (na : A.Nodup) (nd : F.Nodup) (inside : F ⊆ box A B)
    (tiny : (plus A C).length < k*A.length) (boxA : A.length ≤ n)
    (size : n ≤ d*A.length) (bound : (diff A A).length ≤ k*n)
    (dense : n*n ≤ d*F.length) (big : threshold k hj.coords.length d 1 < n) :
    ∃ h W, Seeds F m h W ∧ n*n ≤ (2*hj.patterns.length*d)*W.length := by
  obtain ⟨W,len,q,c⟩ := cube hj.coords.length pk [0] na boxA size bound big
  let P := hj.coords.zip W
  have idx : P.map Prod.fst = hj.coords := List.map_fst_zip (Nat.le_of_eq len.symm)
  have join : P.map Prod.snd = W := List.map_snd_zip (Nat.le_of_eq len)
  have got : Cube A [0] (P.map Prod.snd) q := join.symm ▸ c
  let zone := box (basin C m) (basin C m)
  have lim : zone.length ≤ cost k d m * F.length := by
    have x : (basin C m).length ≤ side k m*n :=
      Nat.le_trans (container na tiny _ _) (Nat.mul_le_mul_left _ boxA)
    rw [show zone = _ from rfl,box_length]
    apply Nat.le_trans (Nat.mul_le_mul x x)
    rw [show side k m*n * (side k m*n) = (side k m)^2*(n*n) by grind,cost,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ dense
  have fp : 0 < F.length := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) dense)
  have cp : 0 < cost k d m := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos pk)) pd
  obtain ⟨l,_,valid,many⟩ := hj.collect zone (rect P F) cp fp lim
    (fun w _ => spread b neg inc got nd inside w)
  let U := select zone (fun j => ∀ a, rect P F j (fill l a))
  have und : U.Nodup := List.filter_sublist.nodup (cleanBox (cleanDiff _ _) (cleanDiff _ _))
  refine ⟨(bits P (wild l)).sum,U.map (first l P),
    ⟨proper hj.full idx got valid,cleanMap und ?_,?_⟩,?_⟩
  · intro i _ j _ eq
    simp only [first,Prod.mk.injEq,add_left_inj] at eq
    exact Prod.ext eq.1 eq.2
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact witnessReady (select_in hj).2
  · rw [List.length_map]
    change F.length ≤ 2*hj.patterns.length*U.length at many
    apply Nat.le_trans dense
    apply Nat.le_trans (Nat.mul_le_mul_left _ many)
    exact Nat.le_of_eq (by grind)

end
end Array101.Abel

#print axioms Array101.Abel.seeds