import ApertureSmallDegree101
/- Crossing balls in the actual dual line arrangement. -/
namespace Aperture101.Radar
open Lean.Grind Classical CapVal101 CapViewAD101 Variation
open CapAD101 (Quad)
noncomputable section
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 1100000
variable {V K M : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {s : List V} {t P Q : List (Quad V)} {x y : V → K} {Z : Quad V → K×K}
  {i j : V} {e f z : Quad V} {r : Nat}

def val (Z : Quad V → K×K) (e : Quad V) (a : K) := (Z e).1*a+(Z e).2

def meets (x y : V→K) (Z : Quad V→K×K) (e f : Quad V) (i : V) :=
  (val Z e (x i) ≤ y i ∧ y i ≤ val Z f (x i)) ∨
  (val Z f (x i) ≤ y i ∧ y i ≤ val Z e (x i))

def dist (s : List V) (x y : V→K) (Z : Quad V→K×K) (e f : Quad V) :=
  (Net.part s (meets x y Z e f)).length

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem flip (s : List V) (x y : V→K) (Z : Quad V→K×K) (e f : Quad V) :
    dist s x y Z e f = dist s x y Z f e := by
  have h : meets x y Z e f = meets x y Z f e := by
    funext i;apply propext;unfold meets;exact or_comm
  unfold dist;rw [h]

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem count_union {p q w : V → Prop} (list : List V)
    (a : ∀ i∈list, p i → q i ∨ w i) :
    (Net.part list p).length ≤ (Net.part list q).length + (Net.part list w).length := by
  rw [←Harvest.mtick,←Harvest.mtick,←Harvest.mtick,←Harvest.msum]
  refine CapAD101.mass_mono ?_
  intro i hi
  have b := a _ hi
  unfold CapAD101.tick; split <;> split <;> split <;> grind

theorem triangle (s : List V) (x y : V→K) (Z : Quad V→K×K) (e f z : Quad V) :
    dist s x y Z e f ≤ dist s x y Z e z+dist s x y Z z f := by
  apply count_union
  intro i _
  unfold meets
  grind

omit [Field K] [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem high {u : List M} (nz : u≠[]) (h : M→K) : ∃ m∈u, ∀ v∈u, h v≤h m := by
  induction u with
  | nil => exact (nz rfl).elim
  | cons v u ih =>
    by_cases k : u=[]
    · exact ⟨v,by simp,by simp [k]⟩
    obtain ⟨q,m,t'⟩ := ih k
    rcases Std.le_total (a:=h q) (b:=h v) with le|ge
    · refine ⟨v,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|a
      · exact Std.le_refl _
      · exact Std.le_trans (t' j a) le
    · refine ⟨q,by simp [m],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|a
      · exact ge
      · exact t' j a

def tests (u v : List M) (h : M→K) :=
  ∀ e∈u, (∃ f∈v, h e ≤ h f) ∧ (∃ f∈v, h f ≤ h e)

theorem choose_tests (u : List M) (h : M→K) :
    ∃ v ⊆ u, v.length ≤ 2 ∧ tests u v h := by
  by_cases n : u=[]
  · exact ⟨[],by simp,by simp,by simp [tests,n]⟩
  obtain ⟨i,a,b⟩ := high n h
  obtain ⟨j,c,d⟩ := high n (fun v => -h v)
  refine ⟨[i,j],?_,by simp,fun e he => ⟨⟨i,by simp,b _ he⟩,⟨j,by simp,?_⟩⟩⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    grind
  · have e' := d _ he
    grind

omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tests.more {u v w : List M} {h : M→K} (good : tests u v h) (inc : v⊆w) :
    tests u w h := by
  intro e he
  obtain ⟨⟨i,hi,k⟩,⟨j,hj,l⟩⟩ := good e he
  exact ⟨⟨i,inc hi,k⟩,⟨j,inc hj,l⟩⟩

theorem eight (u : List M) (a b c d : M→K) :
    ∃ v ⊆ u, v.length≤8 ∧ tests u v a ∧ tests u v b ∧ tests u v c ∧ tests u v d := by
  obtain ⟨A,f,h,i⟩ := choose_tests u a
  obtain ⟨B,g,k,j⟩ := choose_tests u b
  obtain ⟨C,m,p,q⟩ := choose_tests u c
  obtain ⟨D,r,l,o⟩ := choose_tests u d
  refine ⟨A++B++C++D,List.append_subset.mpr ⟨List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨f,g⟩,m⟩,r⟩,?_,i.more ?_,j.more ?_,q.more ?_,o.more ?_⟩
  · simp only [List.length_append];omega
  all_goals intro x hx; simp [hx]

end
end Aperture101.Radar
