import AffineTiny101
namespace Array101.Affinity
open Classical Lean.Grind Array101.Hol Array101.Abel
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {X F Y Z P : List (Map K)}
  {p q a b : Map K} {r s n d k : Nat}

def Pencil (Y : List (Map K)) :=
  (∃m,∀y∈Y,y.m=m) ∨ (∃x z,∀y∈Y,y.atX x=z)

theorem narrow (h : Core P Y b n k) (comm : ∀ a∈P,∀p∈P,a*p=p*a) :
    Pencil Y := by
  by_cases hm : ∀a∈P, a.m=1
  · left; refine ⟨b.m,fun y hy => ?_⟩
    calc
      y.m = (y*b⁻¹*b).m := by rw [Map.undo_right]
      _ = b.m := by rw [Map.scale,hm _ (h.push _ hy)]; grind
  obtain ⟨a,ha,ne⟩ : ∃a∈P,a.m≠1 := by grind
  let z := (1-a.m)⁻¹*a.c
  have e : a.atX z=z := by
    have i : 1-a.m≠0 := by grind
    have j := Field.mul_inv_cancel i
    unfold Map.atX z;grind
  have fixed (x : K) (hx : a.atX x=x) : x=z := by
    unfold Map.atX at hx e
    have : (1-a.m)*(x-z)=0 := by grind
    grind
  right; refine ⟨b⁻¹.atX z,z,fun y hy => ?_⟩
  rw [←Map.eval_mul]
  apply fixed
  rw [←Map.eval_mul,comm a ha _ (h.push _ hy),Map.eval_mul,e]

theorem many (h : Core P Y b n k) (yp : 0<Y.length) :
    ∃Z,Z.Sublist Y ∧ Y.length≤(L P).length*Z.length ∧ Pencil Z := by
  have bnd : ∀y∈Y,True → ∃m∈L P,(y*b⁻¹).m=m :=
    fun y hy _ => ⟨_,entered (h.push y hy),rfl⟩
  have len : count Y (fun _ => True)=Y.length := by simp [count]
  obtain ⟨m,_,e⟩ := witness (Q:=fun m y => (y*b⁻¹).m=m) bnd (by rwa [len])
  rw [len] at e
  refine ⟨Hol.select Y (fun y => (y*b⁻¹).m=m), List.filter_sublist,e,Or.inl ⟨m*b.m,?_⟩⟩
  intro y hy
  calc
    y.m = (y*b⁻¹*b).m := by rw [Map.undo_right]
    _ = m*b.m := by rw [Map.scale,(select_in hy).2]

def pencilFee (d k : Nat) := d*(1+crowd (k^11*d+1))
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem Core.pencil (h : Core P Y b n k) (nd : Y.Nodup)
    (np : 0<n) (size : n≤d*Y.length) :
    ∃Z,Z.Sublist Y ∧ n≤pencilFee d k*Z.length ∧ Pencil Z := by
  by_cases comm : ∀a∈P,∀p∈P,a*p=p*a
  · refine ⟨Y,.refl _,Nat.le_trans size (Nat.mul_le_mul_right _ ?_),narrow h comm⟩
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨a,ha,p,hp,ne⟩ : ∃a∈P,∃p∈P,a*p≠p*a := by grind
  have lim := h.little (by omega : 0<k^11*d+1)
    (Nat.le_trans (h.priceL nd size) (Nat.mul_le_mul_right _ (by omega))) (h.defect ha hp ne)
  obtain ⟨Z,sub,l,pec⟩ := many h (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le np size))
  refine ⟨Z,sub,?_,pec⟩
  unfold pencilFee
  rw [Nat.mul_assoc]
  exact Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_trans l (Nat.mul_le_mul_right _ (by omega))))

end
end Array101.Affinity
#print axioms Array101.Affinity.Core.pencil