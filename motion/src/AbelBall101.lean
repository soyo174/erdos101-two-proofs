import AbelPrune101
/-! A bipartite graph of density 1/d has a two-turn ball containing
at least 1/(4d²) of all n² possible edges. No connected-components
machinery is needed. -/
namespace Array101.Abel
open Lean.Grind Classical
open Lean.Grind.NatModule Lean.Grind.AddCommGroup Lean.Grind.AddCommMonoid
noncomputable section
set_option maxHeartbeats 900000
variable {G I J : Type} [IntModule G] {A B C X Y : List G} {p q h : G} {k n : Nat}

open Array101.Hol Aperture101
variable {E V : Type} {s : List V} {t : List E} {r : Row V E} {d m : Nat}
  {a b c : V → G}

variable {X Y : E → V}

def Reach (t : List E) (X Y : E → V) (e j : E) :=
  ∃ w ∈ t, X w = X e ∧ Y w = Y j

theorem ball (nd : t.Nodup) (np : 0 < s.length)
    (gr : ∀ e ∈ t, X e ∈ s ∧ Y e ∈ s)
    (inj : ∀ e ∈ t, ∀ j ∈ t, X e = X j → Y e = Y j → e = j)
    (dense : s.length*s.length ≤ d*t.length) :
    ∃ e ∈ t, s.length*s.length ≤ 2*d*(2*d)*count t (Reach t X Y e) := by
  let n := s.length
  let heavy := fun i => n ≤ 2*d*frequency t Y (Y i)
  have rare := occasional s t Y (2*d) n (fun e he => (gr _ he).2)
  have part : count t heavy + count t (fun e => 2*d*frequency t Y (Y e) < n) =
      t.length := by
    simpa only [heavy,Nat.not_le] using cntSplit t heavy
  have kept : n*n ≤ 2*d * count t heavy := by
    change n*n ≤ d*t.length at dense
    change 2*d * _ ≤ n*n at rare
    rw [← part,Nat.mul_add] at dense
    rw [Nat.mul_assoc] at rare ⊢
    omega
  have plenty : 0 < count t heavy := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos np np) kept)
  let Q := fun a i => heavy i ∧ X i = a
  obtain ⟨a,_,large⟩ := witness (Q:=Q) (fun i hi e => ⟨_,(gr _ hi).1,e,rfl⟩) plenty
  let W := select t (Q a)
  have len : n ≤ 2*d*W.length := by
    apply Nat.le_of_mul_le_mul_left _ np
    rw [← Nat.mul_assoc s.length (2*d),Nat.mul_comm s.length (2*d),Nat.mul_assoc (2*d)]
    exact Nat.le_trans kept (Nat.mul_le_mul_left _ large)
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos
    (show 0 < W.length from Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np len))
  obtain ⟨te,_,ae⟩ := select_in he
  let U := fun i => select t (fun j => Y j = Y i)
  have rich : W.length*n ≤ 2*d*(tags W U).length :=
    tagsRich (fun i hi => (select_in hi).2.1)
  have high : (tags W U).length ≤ count t (Reach t X Y e) := by
    apply charge (f:=Prod.snd) (tagsClean (show W.Nodup from List.filter_sublist.nodup nd)
      (fun _ _ => List.filter_sublist.nodup nd))
    · intro z hz
      obtain ⟨i,j⟩ := tagged.mp hz
      obtain ⟨ti,_,ai⟩ := select_in i
      obtain ⟨tj,y⟩ := select_in j
      exact selected.mpr ⟨tj,_,ti,ai.trans ae.symm,y.symm⟩
    intro z hz v hv eq
    obtain ⟨i,j⟩ := tagged.mp hz
    obtain ⟨i',j'⟩ := tagged.mp hv
    obtain ⟨ti,_,ai⟩ := select_in i
    obtain ⟨tv,_,av⟩ := select_in i'
    exact Prod.ext (inj _ ti _ tv (ai.trans av.symm)
      ((select_in j).2.symm.trans ((congrArg Y eq).trans (select_in j').2))) eq
  refine ⟨e,te,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right n len)
  rw [Nat.mul_assoc,Nat.mul_assoc (2*d) (2*d)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans rich (Nat.mul_le_mul_left _ high))

end
end Array101.Abel

#print axioms Array101.Abel.ball