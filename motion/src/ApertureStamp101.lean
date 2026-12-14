import ApertureFixed101
/- Reindexing changes only the auxiliary chart, never the physical configuration.
No assumption of a single vertex list or a fixed combinatorial type across ε. -/
namespace Aperture101
open Lean.Grind Classical
attribute [local instance] Ring.intCast Semiring.natCast
universe u v w
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 700000

noncomputable section
variable {V : Type v} {E : Type w}
def choices (l : List E) : Nat → List (List E)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap fun i => (choices l n).map fun t => i :: t

theorem choices_all {Z : Type v} {l t : List Z} {n : Nat} (h : t ⊆ l) (b : t.length ≤ n) :
    t ∈ choices l n := by
  induction n generalizing t with
  | zero => have := List.length_eq_zero_iff.mp (by omega : t.length = 0); simp [choices,this]
  | succ n ih =>
    cases t with
    | nil => simp [choices]
    | cons i t =>
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨i,h (by simp),List.mem_map.mpr ⟨t,ih (fun j hj => h (by simp [hj]))
          (by simp at b; omega),rfl⟩⟩))

def pairs (l : List V) (s : List E) := l.flatMap fun a => s.map fun b => (a,b)
theorem pair_in {Z : Type v} {Q : Type w} {l : List Z} {s : List Q} {a b}
    (h : a ∈ l) (k : b ∈ s) : (a,b) ∈ pairs l s :=
  List.mem_flatMap.mpr ⟨a,h,List.mem_map.mpr ⟨b,k,rfl⟩⟩

variable {r : Row V E} {s u : List V} {t v : List E} {R ε : K}

def stamp (r : Row V E) (s : List V) (e : E) :=
  ((s.idxOf (r.A e),s.idxOf (r.B e)),(s.idxOf (r.C e),s.idxOf (r.D e)))

def face (r : Row V E) (s : List V) (t : List E) :=
  (s.map (fun i => s.idxOf i),t.map (stamp r s))

def faces (n : Nat) :=
  let z := List.range n
  pairs (choices z n) (choices (pairs (pairs z z) (pairs z z)) (n^2))

theorem face_list {n : Nat} (hs : s.length ≤ n) (ht : t.length ≤ n^2) (gr : Ground r s t) :
    face r s t ∈ faces n := by
  have h (i : V) (hi : i ∈ s) : s.idxOf i ∈ List.range n :=
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hi) hs)
  apply pair_in <;> apply choices_all
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact h i hi
  · simpa using hs
  · intro j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    obtain ⟨a,b,c,d⟩ := gr e he
    exact pair_in (pair_in (h _ a) (h _ b)) (pair_in (h _ c) (h _ d))
  · simpa using ht

theorem rank_unique {a b : V} (ha : a ∈ s) (hb : b ∈ s) (h : s.idxOf a = s.idxOf b) : a = b := by
  have eqA := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have eqB := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  have p := List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha)
  have q := List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb)
  rw [eqA,h] at p
  rw [eqB] at q
  exact Option.some.inj (p.symm.trans q)

theorem transport (gr : Ground r s t) (gr' : Ground r u v) (eq : face r s t = face r u v) :
    ∃ f : V → V, (∀ i ∈ s, f i ∈ u) ∧ (∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) ∧
      ∀ e ∈ t, ∃ j ∈ v, f (r.A e) = r.A j ∧ f (r.B e) = r.B j ∧
         f (r.C e) = r.C j ∧ f (r.D e) = r.D j := by
  obtain ⟨vertex,edge⟩ := Prod.mk.inj eq
  have label (i : V) : ∃ j : V, i ∈ s → j ∈ u ∧ u.idxOf j = s.idxOf i := by
    by_cases hi : i ∈ s
    · have hx : s.idxOf i ∈ s.map (fun a => s.idxOf a) := List.mem_map.mpr ⟨i,hi,rfl⟩
      rw [vertex] at hx
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
      exact ⟨j,fun _ => ⟨hj,he⟩⟩
    · exact ⟨i,fun m => (hi m).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice label
  refine ⟨f,fun i hi => (hf i hi).1,?_,?_⟩
  · intro i hi j hj same
    exact rank_unique hi hj (by rw [← (hf i hi).2,← (hf j hj).2,same])
  · intro e he
    have hx : stamp r s e ∈ t.map (stamp r s) := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [edge] at hx
    obtain ⟨j,hj,heq⟩ := List.mem_map.mp hx
    obtain ⟨a,b,c,d⟩ := gr e he
    obtain ⟨a',b',c',d'⟩ := gr' j hj
    obtain ⟨p,q⟩ := Prod.mk.inj heq
    obtain ⟨pa,pb⟩ := Prod.mk.inj p
    obtain ⟨pc,pd⟩ := Prod.mk.inj q
    have go (i k : V) (hi : i ∈ s) (hk : k ∈ u) (e : u.idxOf k = s.idxOf i) : f i = k :=
      rank_unique (hf i hi).1 hk ((hf i hi).2.trans e.symm)
    exact ⟨j,hj,go _ _ a a' pa,go _ _ b b' pb,go _ _ c c' pc,go _ _ d d' pd⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Narrow.transfer (h : Narrow r u v R ε) (gr : Ground r s t)
    (gr' : Ground r u v) (eq : face r s t = face r u v) : Narrow r s t R ε := by
  obtain ⟨f,mem,inj,re⟩ := transport gr gr' eq
  obtain ⟨x,y,g,b,p,fl,q⟩ := h
  refine ⟨fun i => x (f i),fun i => y (f i),?_,fun i hi => b _ (mem i hi),?_,?_,?_⟩
  · intro e he j hj
    obtain ⟨e',he',ae,be,ce,_⟩ := re e he
    obtain ⟨j',hj',_,bj,cj,dj⟩ := re j hj
    simpa only [ae,be,ce,bj,cj,dj] using g _ he' _ hj'
  · intro l hn sub len
    have nodup : (l.map f).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne same => ne (inj i (sub hi) j (sub hj) same)) hn
    have inside : l.map f ⊆ u := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact mem _ (sub hk)
    intro line
    obtain ⟨i,hi,off⟩ := p (l.map f) nodup inside (by simpa using len) line
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,hj,off⟩
  · intro e he
    obtain ⟨e',he',ae,be,ce,de⟩ := re e he
    simpa only [Cross,ae,be,ce,de] using fl _ he'
  · intro e he j hj
    obtain ⟨e',he',ae,be,ce,_⟩ := re e he
    obtain ⟨j',hj',aj,bj,cj,_⟩ := re j hj
    simpa only [ratio,ae,be,ce,aj,bj,cj] using q _ he' _ hj'

/-- A uniform envelope `R` is required for each fixed size, not for all sizes.
Density, ThinLines and physical labels are preserved as arbitrary `keep` data. -/
theorem extract (cp : Supremum K) (hp : 0 < R) (n : Nat)
    (keep : List V → List E → Prop)
    (supply : ∀ ε : K, 0 < ε → ∃ (s : List V) (t : List E),
      keep s t ∧ Ground r s t ∧ s.length ≤ n ∧ t.length ≤ n^2 ∧ Narrow r s t R ε) :
    ∃ (s : List V) (t : List E), keep s t ∧ Ground r s t ∧ Hereditary r s t K := by
  let p := fun a (ε : K) => ∃ (s : List V) (t : List E), keep s t ∧ Ground r s t ∧
    face r s t = a ∧ Narrow r s t R ε
  have mon : ∀ i ∈ faces n, ∀ δ ε, 0 < δ → δ ≤ ε → p i δ → p i ε := by
    intro i _ δ ε _ le' hi
    obtain ⟨s,t,k,g,eq,u⟩ := hi
    exact ⟨s,t,k,g,eq,u.mono le'⟩
  have hit : ∀ ε : K, 0 < ε → ∃ a ∈ faces n, p a ε := by
    intro ε ep
    obtain ⟨s,t,k,g,hs,ht,u⟩ := supply ε ep
    exact ⟨face r s t,face_list hs ht g,s,t,k,g,rfl,u⟩
  obtain ⟨a,_,all⟩ := cofinal (faces n) p mon hit
  obtain ⟨s,t,k,g,eq,_⟩ := all 1 OrderedRing.zero_lt_one
  refine ⟨s,t,k,g,heredity cp hp ?_⟩
  intro ε ep
  obtain ⟨u,v,_,g',eq',w⟩ := all ε ep
  exact w.transfer g g' (eq.trans eq'.symm)

end
end Aperture101
