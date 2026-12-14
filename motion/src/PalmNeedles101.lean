import PalmMeasure101
/-! Ordered point/curve incidence by charging nearby successors. Monotone
paths and two-point uniqueness suffice; no regularity of the spacings or
crossing lemma is needed. -/
namespace Array101.Abel.Palette
open Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 900000
variable {E W : Type} {t : List E} {s : List W} {g : E → W} {x y : E → Nat}
  {k n : Nat}

structure Graphs (t : List E) (s : List W) (g : E → W) (x y : E → Nat) (n : Nat) : Prop where
  present : ∀ i ∈ t, g i ∈ s ∧ x i < n ∧ y i < n
  rising : ∀ i ∈ t, ∀ j ∈ t, g i = g j → i ≠ j →
    (x i < x j ∧ y i < y j) ∨ (x j < x i ∧ y j < y i)
  pins : ∀ i ∈ t, ∀ j ∈ t, ∀ p ∈ t, ∀ q ∈ t, g i = g j → g p = g q →
    x i < x j → x i = x p → y i = y p → x j = x q → y j = y q → g i = g p

def advance (t : List E) (g : E → W) (x y : E → Nat) (k : Nat) (i : E) :=
  ∃ j ∈ t, g i = g j ∧ x i < x j ∧ y i < y j ∧ x j ≤ x i+k ∧ y j ≤ y i+k

theorem near (nd : t.Nodup) (h : Graphs t s g x y n) :
    count t (advance t g x y k) ≤ (n*n)*(k*k) := by
  let p := advance t g x y k
  let f := fun i => if hi : p i then Classical.choose hi else i
  have step (i : E) (hi : p i) : f i ∈ t ∧ g i = g (f i) ∧ x i < x (f i) ∧
      y i < y (f i) ∧ x (f i) ≤ x i+k ∧ y (f i) ≤ y i+k := by
    unfold f
    rw [dif_pos hi]
    exact Classical.choose_spec hi
  let target := box (box (List.range n) (List.range n)) (box (List.range k) (List.range k))
  rw [show (n*n)*(k*k)=target.length by simp [target]]
  let code := fun i => ((x i,y i),(x (f i) - x i - 1,y (f i) - y i - 1))
  change (select t p).length ≤ _
  refine charge (f:=code) (List.filter_sublist.nodup nd) ?_ ?_
  · intro i hi
    obtain ⟨hit,hp⟩ := select_in hi
    obtain ⟨_,_,_,_,_,_⟩ := step _ hp
    obtain ⟨_,xn,yn⟩ := h.present i hit
    simp only [code,target,mem_box,List.mem_range]
    omega
  intro i hi j hj eq
  obtain ⟨hit,hp⟩ := select_in hi
  obtain ⟨hjt,hq⟩ := select_in hj
  obtain ⟨e,gi,xi,yi,_,_⟩ := step _ hp
  obtain ⟨d,gj,xj,yj,_,_⟩ := step _ hq
  simp only [code,Prod.mk.injEq] at eq
  have m := h.pins i hit _ e j hjt _ d gi gj xi eq.1.1 eq.1.2 (by omega) (by omega)
  exact Classical.byContradiction fun ne => by have := h.rising _ hit _ hjt m ne; omega

theorem far (nd : t.Nodup) (h : Graphs t s g x y n) (hk : 0 < k) :
    count t (fun i => ¬ advance t g x y k i) ≤ s.length*((n+n)/k+1) := by
  let p := advance t g x y k
  let target := box s (List.range ((n+n)/k+1))
  rw [show s.length*((n+n)/k+1)=target.length by simp [target]]
  let code := fun i => (g i,(x i+y i)/k)
  change (select t (fun i => ¬p i)).length ≤ _
  refine charge (f:=code) (List.filter_sublist.nodup nd) ?_ ?_
  · intro i hi
    obtain ⟨u,v,w⟩ := h.present _ (select_in hi).1
    exact mem_box.mpr ⟨u,List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add (Nat.le_of_lt v) (Nat.le_of_lt w))))⟩
  intro i hi j hj eq
  obtain ⟨hit,hp⟩ := select_in hi
  obtain ⟨hjt,hq⟩ := select_in hj
  simp only [code,Prod.mk.injEq] at eq
  have limit (a b : Nat) (eq : a/k = b/k) : a ≤ b+k := by
    have upper := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (a/k))
    rw [eq,Nat.succ_mul] at upper
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le upper (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _))
  have ij := limit _ _ eq.2
  have ji := limit _ _ eq.2.symm
  apply Classical.byContradiction
  intro ne
  rcases h.rising _ hit _ hjt eq.1 ne with h1|h2
  · exact hp ⟨_,hjt,eq.1,h1.1,h1.2,by omega,by omega⟩
  exact hq ⟨_,hit,eq.1.symm,h2.1,h2.2,by omega,by omega⟩

theorem incidence (nd : t.Nodup) (h : Graphs t s g x y n) (hk : 0 < k)
    (caps : s.length ≤ n*n) (wide : k*k*k ≤ n) :
    k*t.length ≤ 4*(n*n*n) := by
  have small := Nat.le_trans (Nat.mul_le_mul_left k (near (k:=k) nd h))
    (show k*(n*n*(k*k)) ≤ n*n*n from by
      rw [show k*(n*n*(k*k)) = n*n*(k*k*k) by grind]
      exact Nat.mul_le_mul_left _ wide)
  have up := Nat.mul_le_mul_left k
    (Nat.le_trans (far nd h hk) (Nat.mul_le_mul_right _ caps))
  rw [show k*(n*n*((n+n)/k+1)) = n*n*((n+n)/k*k+k) by grind] at up
  have onek : k ≤ n := Nat.le_trans (show k ≤ k*k*k by
    have t := Nat.mul_le_mul_right k (show 1 ≤ k from hk)
    rw [Nat.one_mul] at t
    have v := Nat.mul_le_mul_right k t
    omega) wide
  have scale : (n+n)/k*k+k ≤ 3*n := by have := Nat.div_mul_le_self (n+n) k; omega
  have large := Nat.le_trans up (Nat.mul_le_mul_left _ scale)
  rw [show n*n*(3*n) = 3*(n*n*n) by grind] at large
  rw [← cntSplit t (advance t g x y k),Nat.mul_add]
  omega

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.incidence
