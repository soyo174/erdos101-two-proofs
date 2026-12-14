import HolonomyGraph101

namespace Array101.Hol
open Lean.Grind Classical Aperture101
set_option maxHeartbeats 900000
variable {V E K : Type} {r : Row V E} {s : List V} {t : List E}
  [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [OrderedRing K] {x : V → K} {δ : K} {n : Nat}

def Defect (r : Row V E) (x : V → K) (n : Nat) (δ : K) (t : List E) :=
  ∃ a v p q, Trace r t a a v p q ∧ v.length ≤ 2*n+1 ∧
    ¬ Box δ (eval x p - eval x q)

theorem defect_short (dp : 0 < δ) (h : ¬Calm r t x n δ) :
    ∃ k : List E, k ⊆ t ∧ 0 < k.length ∧ k.length ≤ 2*n+1 ∧ Defect r x n δ k := by
  unfold Calm at h
  have bad : Defect r x n δ t := by
    apply Classical.byContradiction
    intro stop
    exact h fun a v p q tr len =>
      Classical.byContradiction (fun no => stop ⟨a,v,p,q,tr,len,no⟩)
  obtain ⟨a,v,p,q,tr,len,no⟩ := bad
  obtain ⟨k,kt,l,ok⟩ := tr.support
  refine ⟨k,kt,?_,by omega,a,v,p,q,ok k (fun _ i => i),len,no⟩
  have : 0 < v.length := by
    cases tr with
    | nil => unfold Box at no; grind
    | cons _ _ => simp
  omega


section Pack
variable {N D B : Nat} {W : List E → Prop}

theorem split (T : List E) (p : E → Bool) :
    (T.filter p).length + (T.filter fun e => !(p e)).length = T.length := by
  induction T with
  | nil => rfl
  | cons e l ih => cases q : p e <;> simp [q] <;> omega

def Apart (x y : List E) := ∀ e ∈ x, e ∉ y

def Fitting (T : List E) (W : List E → Prop) (B : Nat) (M : List (List E)) :=
  M.Pairwise Apart ∧ ∀ l ∈ M, l ⊆ T ∧ 0 < l.length ∧ l.length ≤ B ∧ W l

theorem greedy (T : List E) (nd : T.Nodup)
    (supply : ∀ A : List E, A.Sublist T → N ≤ D*A.length →
      ∃ k, k ⊆ A ∧ 0 < k.length ∧ k.length ≤ B ∧ W k) :
    ∃ M, Fitting T W B M ∧ D*T.length < N + D*B*M.length := by
  by_cases dense : N ≤ D*T.length
  · obtain ⟨k,sub,small,len,hk⟩ := supply T (.refl _) dense
    let p := fun e => decide (e ∈ k)
    let J := T.filter p
    let R := T.filter fun e => !(p e)
    have count : J.length + R.length = T.length := split T p
    have hs : R.Sublist T := List.filter_sublist
    have jn : J.Nodup := nd.sublist List.filter_sublist
    have each : J ⊆ k := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    have jb : J.length ≤ B := Nat.le_trans (jn.length_le_of_subset each) len
    have pos : 0 < J.length := by
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil k (show k ≠ [] by
        intro no; simp [no] at small)
      have inc : e ∈ J := List.mem_filter.mpr ⟨sub he,decide_eq_true he⟩
      exact List.length_pos_of_mem inc
    have short : R.length < T.length := by omega
    obtain ⟨M,⟨away,ok⟩,wide⟩ := greedy
      R (nd.sublist hs) (fun A a => supply A (a.trans hs))
    refine ⟨k::M,⟨List.pairwise_cons.mpr ⟨?_,away⟩,?_⟩,?_⟩
    · intro l m e he hl
      have rr := (ok l m).1 hl
      have neg := (List.mem_filter.mp rr).2
      simp [p,he] at neg
    · intro l m
      rcases List.mem_cons.mp m with rfl|hm
      · exact ⟨sub,small,len,hk⟩
      · exact ⟨fun _ i => hs.subset ((ok l hm).1 i),(ok l hm).2⟩
    · rw [List.length_cons,Nat.mul_succ,← count,Nat.mul_add]
      have := Nat.mul_le_mul_left D jb
      omega
  · exact ⟨[],⟨by simp,by simp⟩,by simpa using Nat.lt_of_not_ge dense⟩
termination_by T.length
decreasing_by exact short

theorem collect (nd : t.Nodup) (dense : N ≤ D*t.length) (dp : 0 < δ)
    (cond : ∀ F, F.Sublist t → N ≤ 2*D*F.length →
      ∃ l : List E, l ⊆ F ∧ W l ∧ ¬Calm r l x n δ)
    (mono : ∀ l k, k ⊆ l → W l → W k) :
    ∃ M, Fitting t (fun k => W k ∧ Defect r x n δ k) (2*n+1) M ∧
      N < 2*D*(2*n+1)*M.length := by
  have call (F) (f : List.Sublist F t) (d : N ≤ 2*D*F.length) :
      ∃ k : List E, k ⊆ F ∧ 0 < k.length ∧ k.length ≤ 2*n+1 ∧
        (W k ∧ Defect r x n δ k) := by
    obtain ⟨l,z,u,v⟩ := cond F f d
    obtain ⟨k,i,a,b,d⟩ := defect_short dp v
    exact ⟨k,fun _ m => z (i m),a,b,mono l k i u,d⟩
  obtain ⟨M,m,h⟩ := greedy t nd call
  rw [Nat.mul_assoc 2 D t.length] at h
  exact ⟨M,m,by omega⟩

end Pack
end Array101.Hol
#print axioms Array101.Hol.defect_short
#print axioms Array101.Hol.greedy
#print axioms Array101.Hol.collect
