import OrderedDual101
namespace Array101.Ordered
open Lean.Grind Classical Aperture101 Aperture101.Variation Array101.Law
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1400000
variable {K I : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {l : List I} {a b c P Q w f : I → K}
  {p q z t ε α β u v : K}


def sign (x α t : K) : K := if x < α then -1 else if α < x then 1 else t

theorem boxsign (ht : -1 ≤ t ∧ t ≤ 1) (x α : K) :
    -1 ≤ sign x α t ∧ sign x α t ≤ 1 := by
  unfold sign
  split <;> grind

theorem least (P : I → Prop) (a : I → K) (ex : ∃ i ∈ l, P i) :
    ∃ i ∈ l, P i ∧ ∀ j ∈ l, P j → a i ≤ a j := by
  induction l with
  | nil => simp at ex
  | cons x l ih =>
    by_cases g : ∃ i ∈ l, P i
    · obtain ⟨i,hi,hp,low⟩ := ih g
      by_cases cmp : P x ∧ a x ≤ a i
      · refine ⟨x,by simp,cmp.1,?_⟩
        intro j hj hjp
        rcases List.mem_cons.mp hj with rfl|hj
        · grind
        exact Std.le_trans cmp.2 (low j hj hjp)
      refine ⟨i,by simp [hi],hp,?_⟩
      intro j hj hjp
      rcases List.mem_cons.mp hj with rfl|hj
      · grind
      exact low j hj hjp
    obtain ⟨i,hi,ok⟩ := ex
    have hx : i = x := by
      rcases List.mem_cons.mp hi with a|a
      · exact a
      exact (g ⟨i,a,ok⟩).elim
    subst x
    refine ⟨i,hi,ok,?_⟩
    intro j hj hjp
    rcases List.mem_cons.mp hj with rfl|hj
    · grind
    exact (g ⟨j,hj,hjp⟩).elim

def score (l : List I) (a : I → K) (α t : K) := tot l (fun i => sign (a i) α t)

theorem score_crossing (l : List I) (a : I → K) (ne : ∃ i, i ∈ l) :
    ∃ α, score l a α (-1) ≤ 0 ∧ 0 ≤ score l a α 1 := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨M,hM,_,high⟩ := least (l:=l) (fun _ => True) (fun j => -a j) ⟨i,hi,trivial⟩
  have atM : score l a (a M) (-1) ≤ 0 := by
    have le : tot l (fun j => sign (a j) (a M) (-1)) ≤ tot l (fun _ => (0:K)) := by
      apply mono
      intro j hj
      have := high _ hj trivial
      unfold sign
      grind
    rw [const] at le
    unfold score
    grind
  obtain ⟨m,hm,nonpos,small⟩ := least (l:=l) (fun j => score l a (a j) (-1) ≤ 0)
    a ⟨M,hM,atM⟩
  refine ⟨a m,nonpos,?_⟩
  by_cases e : ∃ j ∈ l, a j < a m
  · obtain ⟨j,hj,lo,hi⟩ := least (fun j => a j < a m) (fun j => -a j) e
    have g : 0 ≤ score l a (a j) (-1) := by
      by_cases y : score l a (a j) (-1) ≤ 0
      · have := small _ hj y; grind
      grind
    apply Std.le_trans g
    apply mono
    intro z hz
    have := hi _ hz
    unfold sign
    grind
  apply nn
  intro j hj
  have notlt : ¬ a j < a m := fun lt => e ⟨j,hj,lt⟩
  unfold sign
  grind

theorem interp (l : List I) (a : I → K) (α t : K) :
    2*score l a α t = (1+t)*score l a α 1 + (1-t)*score l a α (-1) := by
  unfold score
  rw [← distribute,← distribute,← distribute,← plus]
  apply same
  intro i _
  unfold sign
  split <;> grind

theorem blend (pos : 0 ≤ p) (neg : q ≤ 0) :
    ∃ t : K, (-1 ≤ t ∧ t ≤ 1) ∧ (1+t)*p+(1-t)*q = 0 := by
  by_cases d : 0 < p-q
  · let t := -(p+q)*(p-q)⁻¹
    have inv := Field.mul_inv_cancel (show p-q ≠ 0 by grind)
    have eq : (p-q)*t = -(p+q) := by
      change (p-q)*(-(p+q)*(p-q)⁻¹) = -(p+q)
      rw [← Semiring.mul_assoc,CommRing.mul_comm (p-q),Semiring.mul_assoc,inv]
      grind
    exact ⟨t,⟨mulDrop d (by grind),mulDrop d (by grind)⟩,by grind⟩
  exact ⟨0,by grind,by grind⟩

theorem balanced (l : List I) (a : I → K) (ne : ∃ i, i ∈ l) :
    ∃ α t : K, (-1 ≤ t ∧ t ≤ 1) ∧ score l a α t = 0 := by
  obtain ⟨α,n,p⟩ := score_crossing l a ne
  obtain ⟨t,h,e⟩ := blend p n
  have := interp l a α t
  exact ⟨α,t,h,by grind⟩

def matchSign (u v : K) : K := if 0 ≤ u+v then 1 else -1

theorem tie (_hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    u*v ≤ (u+v)*matchSign u v := by
  unfold matchSign
  by_cases p : 0 ≤ u
  · have := OrderedRing.mul_le_mul_of_nonneg_left hv.2 p
    by_cases q : 0 ≤ v
    · split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left (show v ≤ 0 by grind) p
    split <;> grind
  have h : 0 ≤ -u := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hv.1 h
  by_cases q : v ≤ 0
  · split <;> grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ v by grind) h
  split <;> grind

theorem signal (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) (x y α β : K) :
    let s := sign x α u
    let t := sign y β v
    let r := sign (x+y) (α+β) (matchSign u v)
    1 ≤ s*r + t*r - s*t + (if x = α ∧ y = β then (1:K) else 0) := by
  have := tie hu hv
  dsimp only [sign]
  (repeat' split) <;> grind

end
end Array101.Ordered
#print axioms Array101.Ordered.balanced
#print axioms Array101.Ordered.signal