import PalmRuler101
import PalmFlat101
/-! Uniform simultaneous retraction of every bounded-size angular pattern.
Only angular values are perturbed; physical positions and line records are not. -/
namespace Array101.Abel.Palette
open Lean.Grind Classical Array101.Hol Aperture101
open CapAD101 (Quad)
open Aperture101.Net (dots)
attribute [local instance] Ring.intCast Semiring.natCast
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {V : Type} {η R : K}

abbrev Task (K : Type) := K → K → K → K → K → Prop

def Focus (P : Task K) (a b c d : K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ u v z r : K,
    P δ u v z r ∧ Box ε (u-a) ∧ Box ε (v-b) ∧ Box ε (z-c) ∧ Box ε (r-d)

private def Miss (s : List Nat) (P : Task K) (R η ε : K) (x : Nat → K) :=
  (∀ i ∈ s, Box R (x i)) ∧
  ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ y : Nat → K, (∀ i ∈ s, Box η (x i-y i)) →
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, ∃ l ∈ s, P δ (x i) (x j) (x k) (x l) ∧
      ¬Focus P (y i) (y j) (y k) (y l)

private theorem fixed (cp : Supremum K) (s : List Nat) (P : Task K) (R : K) (hp : 0 < η) :
    ∃ ε : K, 0 < ε ∧ ∀ x, ¬Miss s P R η ε x := by
  apply Classical.byContradiction
  intro hn
  have all (ε : K) (ep : 0 < ε) : ∃ x, Miss s P R η ε x :=
    Classical.byContradiction fun bad => hn ⟨ε,ep,fun x h => bad ⟨x,h⟩⟩
  obtain ⟨y,reach⟩ := pin cp (P:=Miss s P R η)
    (fun _ _ _ h _ ⟨m,δ,pp,le,w⟩ => ⟨m,δ,pp,Std.le_trans le h,w⟩)
    all s R (fun _ _ _ ok => ok.1)
  let task := fun (q : (Nat×Nat)×(Nat×Nat)) (ε : K) =>
    ¬Focus P (y q.1.1) (y q.1.2) (y q.2.1) (y q.2.2) ∧
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ u v z r : K,
      P δ u v z r ∧ Box ε (u-y q.1.1) ∧ Box ε (v-y q.1.2) ∧
        Box ε (z-y q.2.1) ∧ Box ε (r-y q.2.2)
  let U := box (box s s) (box s s)
  have up : ∀ q ∈ U, ∀ e f : K, 0 < e → e ≤ f → task q e → task q f := by
    intro q _ e f _ le z
    obtain ⟨m,δ,p,b,u,v,x,w,h,r,i,j,k⟩ := z
    exact ⟨m,δ,p,Std.le_trans b le,u,v,x,w,h,r.widen le,i.widen le,j.widen le,k.widen le⟩
  have allq (ε : K) (ep : 0 < ε) : ∃ q ∈ U, task q ε := by
    obtain ⟨a,pa,ae,ah⟩ := small ep hp
    obtain ⟨x,⟨_,δ,p,le,fail⟩,near⟩ := reach a pa
    obtain ⟨i,hi,j,hj,k,hk,l,hl,yes,no⟩ := fail y (fun i hi => (near i hi).widen ah)
    exact ⟨((i,j),k,l),mem_box.mpr ⟨mem_box.mpr ⟨hi,hj⟩,mem_box.mpr ⟨hk,hl⟩⟩,
      no,δ,p,Std.le_trans le ae,x i,x j,x k,x l,yes,(near i hi).widen ae,
      (near j hj).widen ae,(near k hk).widen ae,(near l hl).widen ae⟩
  obtain ⟨q,_,h⟩ := cofinal U task up allq
  exact (h η hp).1 (fun ε ep => (h ε ep).2)

theorem snap (cp : Supremum K) (n : Nat) (P : Task K) (R : K)
    (rp : 0 < R) (hp : 0 < η) :
    ∃ ε : K, 0 < ε ∧ ∀ {s : List V} {t : List (Quad V)} {x : V → K},
      s.length ≤ n → Ground dots s t → (∀ i ∈ s, Box R (x i)) →
      ∀ {δ}, 0 < δ → δ ≤ ε → (∀ e ∈ t, P δ (x e.a) (x e.b) (x e.c) (x e.d)) →
      ∃ y : V → K, (∀ i ∈ s, Box η (x i-y i)) ∧
        ∀ e ∈ t, Focus P (y e.a) (y e.b) (y e.c) (y e.d) := by
  obtain ⟨ε,ep,ban⟩ := fixed cp (List.range n) P R hp
  refine ⟨ε,ep,?_⟩
  intro s t x sz gr bd δ dp le hold
  let X := fun i : Nat => if hi : i < s.length then x s[i] else 0
  have read (i : V) (hi : i ∈ s) : X (s.idxOf i) = x i := by
    unfold X
    have u := List.idxOf_lt_length_of_mem hi
    rw [dif_pos u,List.getElem_idxOf u]
  have mem (i : V) (hi : i ∈ s) : s.idxOf i ∈ List.range n :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hi) sz)
  apply Classical.byContradiction
  intro no
  apply ban X
  refine ⟨?_,δ,dp,le,?_⟩
  · intro i _
    unfold X
    split
    · exact bd _ (List.getElem_mem _)
    unfold Box;grind
  intro Y h
  let y : V → K := fun i => Y (s.idxOf i)
  have near (i : V) (hi : i ∈ s) : Box η (x i-y i) := by
    rw [←read i hi]; exact h _ (mem i hi)
  have bad : ∃ e ∈ t, ¬ Focus P (y e.a) (y e.b) (y e.c) (y e.d) := by
    apply Classical.byContradiction
    intro all
    exact no ⟨y,near,fun e he => Classical.byContradiction fun g => all ⟨e,he,g⟩⟩
  obtain ⟨e,he,q⟩ := bad
  obtain ⟨a,b,c,d⟩ := gr e he
  refine ⟨_,mem _ a,_,mem _ b,_,mem _ c,_,mem _ d,?_,q⟩
  rw [read _ a,read _ b,read _ c,read _ d]
  exact hold _ he

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.snap
