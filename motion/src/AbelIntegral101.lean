import AbelLattice101

/-! One genuinely integral dependence, simultaneous in ALL targets.
This is stronger than merely finding a collision individually in any
one target. -/
namespace Array101.Abel.Lattice
open Lean.Grind Classical Aperture101
open Lean.Grind.IntModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 1200000
variable {E V G : Type} [IntModule G] {s : List V} {t : List E} {r : Row V E}
  {a b c : V → G} {x y : Vector V} {u : List (Slot V)}

def eval (u : List (Slot V)) (f : Slot V → G) (x : Vector V) :=
  (u.map (fun i => x i • f i)).sum

theorem eval_unit (u : List (Slot V)) (f : Slot V → G) (i v) (nd : u.Nodup) :
    eval u f (unit i v) = if (i,v) ∈ u then f (i,v) else 0 := by
  induction u with
  | nil => simp [eval]
  | cons z u ih =>
    obtain ⟨hz,n⟩ := List.nodup_cons.mp nd
    change unit i v z • f z + eval u f (unit i v) = _
    rw [ih n]
    by_cases eq : z = (i,v)
    · subst z
      simp [unit,hz,one_zsmul,add_zero]
    simp [unit,eq,Ne.symm eq,zero_zsmul,zero_add]

theorem eval_sub (u : List (Slot V)) (f : Slot V → G) (x y : Vector V) :
    eval u f (fun i => x i-y i) = eval u f x - eval u f y := by
  induction u with
  | nil => simp [eval]; grind
  | cons i u ih =>
    simp only [eval,List.map_cons,List.sum_cons,sub_zsmul] at *
    grind

theorem eval_add (u : List (Slot V)) (f : Slot V → G) (x y : Vector V) :
    eval u f (fun i => x i+y i) = eval u f x + eval u f y := by
  induction u with
  | nil => simp [eval,add_zero]
  | cons i u ih =>
    simp only [eval,List.map_cons,List.sum_cons,add_zsmul] at *
    grind

theorem eval_zero (u : List (Slot V)) (f : Slot V → G) :
    eval u f (fun _ => 0) = 0 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp only [eval,List.map_cons,List.sum_cons,zero_zsmul,zero_add] at *; exact ih

theorem eval_scaled (u : List (Slot V)) (f : Slot V → G) (k : Int) (x : Vector V) :
    eval u f (fun i => k*x i) = k • eval u f x := by
  induction u with
  | nil => exact (zsmul_zero k).symm
  | cons i u ih =>
    simp only [eval,List.map_cons,List.sum_cons,mul_zsmul,zsmul_add] at *
    rw [ih]

def rel (r : Row V E) (a b c : V → G) (e : E) := a (r.A e) + b (r.B e) - c (r.C e)
def signed (r : Row V E) (w : List (E × Int)) (a b c : V → G) :=
  (w.map fun z => z.2 • rel r a b c z.1).sum

def load (w : List (E × Int)) := Hol.total w (fun z => z.2.natAbs+1)
def unitTrade (t : List E) (r : Row V E) (n : Nat) :=
  ∃ e ∈ t, ∃ j ∈ t, r.C e ≠ r.C j ∧
    ∃ w : List (E × Int), (∀ v ∈ w, v.1 ∈ t) ∧ load w ≤ n ∧
      ∀ {G : Type} [IntModule G] (a b c : V → G),
        signed r w a b c = c (r.C e) - c (r.C j)

theorem eval_sum (u : List (Slot V)) (f : Slot V → G)
    (w : List (E × Int)) (mem : ∀ v ∈ w, v.1 ∈ t)
    (every : ∀ e ∈ t, eval u f (row r e) = rel r a b c e) :
    eval u f (fun i => (w.map (fun v => v.2 * row r v.1 i)).sum) = signed r w a b c := by
  induction w with
  | nil => exact eval_zero u f
  | cons z w ih =>
    change eval u f (fun i => z.2 * row r z.1 i +
      (w.map (fun v => v.2 * row r v.1 i)).sum) = z.2 • rel r a b c z.1 + signed r w a b c
    rw [eval_add,eval_scaled,every _ (mem _ (by simp)),ih (fun v hv => mem _ (by simp [hv]))]

theorem integral (nd : s.Nodup) (g : Ground r s t) (q : Conflict t r) :
    ∃ n, unitTrade t r n := by
  obtain ⟨e,he,j,hj,ne,w,mem,eq⟩ := q
  refine ⟨_,e,he,j,hj,ne,w,mem,Nat.le_refl _,?_⟩
  intro G i a b c
  let L := box ([0,1,2] : List (Fin 3)) s
  have n : L.Nodup := cleanBox (by decide) nd
  let f := fun z : Slot V => if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else c z.2
  have E (k) (v : V) (hk : k ∈ ([0,1,2] : List (Fin 3))) (hv : v ∈ s) :
      eval L f (unit k v) = f (k,v) := by rw [eval_unit _ _ _ _ n,if_pos (mem_box.mpr ⟨hk,hv⟩)]
  have A : ∀ p ∈ t, eval L f (row r p) = rel r a b c p := by
    intro p hp
    obtain ⟨x,y,z,_⟩ := g _ hp
    unfold row
    rw [eval_sub,eval_add,E _ _ (by decide) x,E _ _ (by decide) y,E _ _ (by decide) z]
    rfl
  have sum := eval_sum L f w mem A
  have ee := funext eq
  rw [ee,eval_sub,E _ _ (by decide) (g _ he).2.2.1,E _ _ (by decide) (g _ hj).2.2.1] at sum
  exact sum.symm

end
end Array101.Abel.Lattice

#print axioms Array101.Abel.Lattice.integral