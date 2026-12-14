import PaletteMajority101

/-! Horizontal tree charge with no moving blocks. A pair has a designated 
cell at each level, even if its intersection is not a marked row. Only
rows and billed pairs are deleted. No test at one prime appears in the
choice of the surviving family. -/
namespace Array101.Palette
open Classical
noncomputable section
variable {V M I : Type}

structure RankGrid (V M I : Type) where
  labels : M → List V
  rowCell : Nat → M → I
  crossCell : Nat → V × V → I
  coarser : ∀ {j k : Nat} {e : M} {p : V × V}, j ≤ k →
    rowCell k e = crossCell k p → rowCell j e = crossCell j p

namespace RankGrid
variable (G : RankGrid V M I)

def toll (j : Nat) (b : I) (c : V → Bool) (p : V × V) : Bool :=
  decide (G.crossCell j p = b ∧ c p.1 ≠ c p.2)

def loss (j : Nat) (b : I) (c : V → Bool) (e : M) : Bool :=
  decide (G.rowCell j e = b ∧ mixed G.labels c e = true)

/-- Connectivity on surviving rows of the designated cell, in its cut form. -/
def Joined (j : Nat) (F : List M) (p : V × V) : Prop :=
  ∀ c : V → Bool, (∀ e∈F, G.rowCell j e = G.crossCell j p →
    mixed G.labels c e ≠ true) → c p.1 = c p.2

def due (j : Nat) (F : List M) (b : I) (c : V → Bool) (p : V × V) : Bool :=
  G.toll j b c p && decide (G.Joined j F p)

def Settled (H j : Nat) (R : List M) (P : List (V × V)) :=
  ∀ b c, (P.filter (G.toll j b c)).length ≤ H * (R.filter (G.loss j b c)).length

def Safe (H j : Nat) (R : List M) (P : List (V × V)) (F : List M) : Prop :=
  ∀ b c, (P.filter (G.due j F b c)).length ≤ H * (R.filter (G.loss j b c)).length

variable {G} {H j k J : Nat} {R F : List M} {P : List (V × V)}
  {p : V × V} {b : I} {c : V → Bool}

theorem not_billed (jk : j ≤ k) (s : F.Sublist (R.filter fun e => !(G.loss j b c e)))
    (h : G.Joined k F p) : G.toll j b c p ≠ true := by
  intro hc
  obtain ⟨eq,d⟩ := of_decide_eq_true hc
  apply d
  apply h c
  intro e he w m
  have f := (List.mem_filter.mp (s.subset he)).2
  have x : G.loss j b c e = true := decide_eq_true ⟨(G.coarser jk w).trans eq,m⟩
  simp [x] at f

theorem settle (a : G.Settled H j R P) (F : List M) : G.Safe H j R P F := by
  intro b c
  have e : P.filter (G.due j F b c) =
      (P.filter (G.toll j b c)).filter (fun p=>decide (G.Joined j F p)) := by
    rw [List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  rw [e]
  exact Nat.le_trans (List.length_filter_le _ _) (a b c)

theorem restore (jk : j ≤ k) (s : F.Sublist (R.filter fun e => !(G.loss j b c e)))
    (h : G.Safe H k (R.filter fun e => !(G.loss j b c e))
      (P.filter fun p => !(G.toll j b c p)) F) : G.Safe H k R P F := by
  intro B C
  have e : P.filter (G.due k F B C) =
      (P.filter fun p => !(G.toll j b c p)).filter (G.due k F B C) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases a : G.Joined k F p
    · have hold := not_billed jk s a
      simp [hold]
    · simp [due,a]
  rw [e]
  exact Nat.le_trans (h B C) (Nat.mul_le_mul_left _
    ((List.filter_sublist (l:=R)).filter _).length_le)

theorem prune (G : RankGrid V M I) (H J j : Nat) (R : List M) (P : List (V × V)) :
    ∃ F : List M, F.Sublist R ∧ H*R.length ≤ H*F.length + P.length ∧
      ∀ k, j ≤ k → k ≤ J → G.Safe H k R P F := by
  by_cases ok : G.Settled H j R P
  · by_cases next : j < J
    · obtain ⟨F,f,b,h⟩ := prune G H J (j+1) R P
      refine ⟨F,f,b,?_⟩
      intro k jk kj
      by_cases e : j = k
      · exact e ▸ settle ok F
      exact h k (by omega) kj
    refine ⟨R,List.Sublist.refl _,Nat.le_add_right _ _,?_⟩
    intro k jk kj
    have e : j = k := by omega
    exact e ▸ settle ok R
  have bad : ∃ b c, H*(R.filter (G.loss j b c)).length < (P.filter (G.toll j b c)).length := by
    apply Classical.byContradiction
    intro none
    exact ok fun b c => Nat.le_of_not_gt fun x => none ⟨b,c,x⟩
  obtain ⟨b,c,t⟩ := bad
  let r := R.filter fun e => !(G.loss j b c e)
  let l := P.filter fun p => !(G.toll j b c p)
  have A : (P.filter (G.toll j b c)).length + l.length = P.length := by
    rw [← List.length_append]
    exact (List.filter_append_perm _ _).length_eq
  have B : (R.filter (G.loss j b c)).length + r.length = R.length := by
    rw [← List.length_append]
    exact (List.filter_append_perm _ _).length_eq
  have dec : l.length < P.length := by omega
  obtain ⟨F,f,y,w⟩ := prune G H J j r l
  refine ⟨F,f.trans List.filter_sublist,?_,fun k jk kj => restore jk f (w k jk kj)⟩
  have e := congrArg (fun n=>H*n) B
  simp only [Nat.mul_add] at e
  omega
termination_by (J-j,P.length)
decreasing_by all_goals decreasing_tactic

theorem Safe.mono {L D : List M} (a : G.Safe H j R P F) (f : L.Sublist F) (r : R.Sublist D) :
    G.Safe H j D P L := by
  intro b c
  have t : P.filter (G.due j L b c) =
      (P.filter (G.due j F b c)).filter (G.due j L b c) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases s : G.Joined j L p
    · have l : G.Joined j F p := fun C h => s C fun e he => h e (f.subset he)
      simp [due,s,l]
    · simp [due,s]
  rw [t]
  exact Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans (a b c) (Nat.mul_le_mul_left _ (r.filter _).length_le))

/-- One surviving family, with a charge per tree rather than per level,
    simultaneously valid for all colors, primes or other tests. -/
theorem forest (g : List (RankGrid V M I)) (H J : Nat) (R : List M) (P : List (V × V)) :
    ∃ F : List M, F.Sublist R ∧ H*R.length ≤ H*F.length + g.length*P.length ∧
      ∀ G∈g, ∀ j, j ≤ J → G.Safe H j R P F := by
  induction g generalizing R with
  | nil => exact ⟨R,List.Sublist.refl _,Nat.le_add_right _ _,by simp⟩
  | cons G g ih =>
    obtain ⟨L,sl,cl,pl⟩ := prune G H J 0 R P
    obtain ⟨F,sf,cf,pf⟩ := ih L
    refine ⟨F,sf.trans sl,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    intro T h j hj
    rcases List.mem_cons.mp h with rfl | ht
    · exact (pl j (Nat.zero_le _) hj).mono sf (List.Sublist.refl _)
    · exact (pf T ht j hj).mono (List.Sublist.refl _) sl

def pairs (s t : List V) : List (V × V) := s.flatMap fun i => t.map (i, ·)

theorem size_pairs (s t : List V) : (pairs s t).length = s.length * t.length := by
  induction s with
  | nil => simp [pairs]
  | cons i s ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem clean_pairs {A B : List V} (l : A.Nodup) (r : B.Nodup) : (pairs A B).Nodup := by
  induction A with
  | nil => simp [pairs]
  | cons i A ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp l
    rw [pairs,List.flatMap_cons,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_,ih q,?_⟩
    · exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) r
    intro e he f hf eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,hx,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hf
    have w : i = x := congrArg Prod.fst eq
    exact p (w.symm ▸ hx)

def site (G : RankGrid V M I) (R : List M) (j : Nat) (b : I) :=
  R.filter fun e => decide (G.rowCell j e = b)

theorem Safe.rectangle (z : G.Safe H j R P F) {A B : List V} (l : A.Nodup) (r : B.Nodup)
    (all : ∀ i∈A, ∀ k∈B, (i,k)∈P ∧ G.crossCell j (i,k) = b ∧ G.Joined j F (i,k))
    (u : V → Bool) (v : Bool) :
    cnt u v A * cnt u (!v) B ≤ H * ((G.site R j b).filter (mixed G.labels u)).length := by
  let a := A.filter fun i => u i == v
  let d := B.filter fun i => u i == (!v)
  have t : pairs a d ⊆ P.filter (G.due j F b u) := by
    intro e he
    obtain ⟨i,hi,hk⟩ := List.mem_flatMap.mp he
    obtain ⟨k,hkd,rfl⟩ := List.mem_map.mp hk
    obtain ⟨i₀,i₁⟩ := List.mem_filter.mp hi
    obtain ⟨k₀,k₁⟩ := List.mem_filter.mp hkd
    obtain ⟨g₀,g₁,g₂⟩ := all i i₀ k k₀
    have diff : u i ≠ u k := by
      have p : u i = v := eq_of_beq i₁
      have q : u k = (!v) := eq_of_beq k₁
      rw [p,q]
      cases v <;> decide
    apply List.mem_filter.mpr
    exact ⟨g₀,by simp [due,toll,g₁,diff,g₂]⟩
  have e : (G.site R j b).filter (mixed G.labels u) = R.filter (G.loss j b u) := by
    rw [site,List.filter_filter]
    apply List.filter_congr
    intro i hi
    simp [loss,Bool.and_comm]
  change a.length * d.length ≤ _
  rw [← size_pairs,e]
  have f : (pairs a d).Nodup := clean_pairs (l.sublist List.filter_sublist) (r.sublist List.filter_sublist)
  exact Nat.le_trans (f.length_le_of_subset t) (z b u)

def Safe.bridge {A B : List V} (z : G.Safe H j R P F) (l : A.Nodup) (r : B.Nodup)
    (all : ∀ i∈A, ∀ k∈B, (i,k)∈P ∧ G.crossCell j (i,k) = b ∧ G.Joined j F (i,k))
    (clean : R.Nodup) {X : Book V M T} (view : G.labels = X.labels)
    {q : Nat} (books : List T) (sub : G.site R j b ⊆ books.flatMap X.rows)
    (gap : 2 * X.D * H * (books.flatMap X.rows).length < X.z * (q * min A.length B.length)) :
    Bridge X q A B where
  H := H
  localRows := G.site R j b
  books := books
  clean := clean.sublist List.filter_sublist
  sub := sub
  cut := by rw [←view]; exact z.rectangle l r all
  gap := gap

theorem Joined.of_fan {i k a b : V} {e f g : M}
    (e0 : e∈F) (f0 : f∈F) (g0 : g∈F)
    (c1 : G.rowCell j f = G.crossCell j (i,k))
    (c2 : G.rowCell j e = G.crossCell j (i,k))
    (c3 : G.rowCell j g = G.crossCell j (i,k))
    (h1 : i∈G.labels f) (h2 : b∈G.labels f) (h3 : b∈G.labels e)
    (h4 : a∈G.labels e) (h5 : a∈G.labels g) (h6 : k∈G.labels g) :
    G.Joined j F (i,k) := by
  intro u s
  have eq {x : M} (p : x∈F) (q : G.rowCell j x = G.crossCell j (i,k))
      {i' k' : V} (l : i'∈G.labels x) (r : k'∈G.labels x) : u i' = u k' :=
    Classical.byContradiction (fun h => s x p q (decide_eq_true ⟨i',l,k',r,h⟩))
  exact (eq f0 c1 h1 h2).trans ((eq e0 c2 h3 h4).trans (eq g0 c3 h5 h6))

end RankGrid
end
end Array101.Palette
#print axioms Array101.Palette.RankGrid.forest
#print axioms Array101.Palette.RankGrid.Safe.bridge
#print axioms Array101.Palette.RankGrid.Joined.of_fan