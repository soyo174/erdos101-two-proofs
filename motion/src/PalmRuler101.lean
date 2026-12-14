import PalmSelf101

/-! Monotone levels of a genuinely curved chart force distinct-value
sparsity uniformly over all subpalettes, hence a heavy physical atom. -/
namespace Array101.Abel.Palette
open Lean.Grind Classical Array101.Hol
noncomputable section
set_option maxHeartbeats 900000
variable {V E : Type} [LE V] [LT V] [Std.IsLinearOrder V] [Std.LawfulOrderLT V]
  {s : List V} {t : List E} {a b c : E → V} {L : Nat}

structure Web (t : List E) (a b c : E → V) : Prop where
  rise : ∀ i ∈ cross t c, ∀ j ∈ cross t c, curve a i = curve a j → i ≠ j →
    (b i.1 < b j.1 ∧ b i.2 < b j.2) ∨ (b j.1 < b i.1 ∧ b j.2 < b i.2)
  fix : ∀ i ∈ cross t c, ∀ j ∈ cross t c, ∀ p ∈ cross t c, ∀ q ∈ cross t c,
    curve a i = curve a j → curve a p = curve a q → b i.1 ≠ b j.1 →
    curve b i = curve b p → curve b j = curve b q → curve a i = curve a p

def rank (s : List V) (u : V) := count s (fun v => v < u)

theorem before {x y : V} (hx : x ∈ s) (lt : x < y) :
    rank s x < rank s y := by
  have one : 0 < count s (fun i => i = x) :=
    List.length_pos_of_mem (show x ∈ select s (fun i => i = x) from selected.mpr ⟨hx,rfl⟩)
  have h : rank s x + count s (fun i => i = x) ≤ rank s y := by
    unfold rank
    rw [count_total,count_total,count_total,← total_plus]
    refine total_mono s ?_
    intro i _
    unfold yes
    split <;> split <;> split <;> grind
  omega

theorem rank_exact {x y : V} (hx : x ∈ s) (hy : y ∈ s) (eq : rank s x = rank s y) :
    x = y := by
  have f : ¬x<y := fun h => Nat.ne_of_lt (before hx h) eq
  have g : ¬y<x := fun h => Nat.ne_of_lt (before hy h) eq.symm
  grind

omit [Std.IsLinearOrder V] in
theorem rank_bound {x : V} (hx : x ∈ s) : rank s x < s.length := by
  have one : 0 < count s (fun i => ¬i < x) :=
    List.length_pos_of_mem (show x ∈ select s (fun i => ¬i < x) from selected.mpr ⟨hx,Preorder.lt_irrefl _⟩)
  have h := cntSplit s (fun i => i < x)
  unfold rank
  omega

theorem Web.graphs (h : Web t a b c) (ab : Simple s t a b) :
    Graphs (cross t c) (box s s) (curve a) (fun i => rank s (b i.1))
      (fun i => rank s (b i.2)) s.length := by
  have gr (i : E×E) (hi : i ∈ cross t c) : curve a i ∈ box s s ∧ b i.1 ∈ s ∧ b i.2 ∈ s := by
    obtain ⟨h₁,h₂⟩ := mem_box.mp (select_in hi).1
    exact ⟨mem_box.mpr ⟨(ab.1 _ h₁).1,(ab.1 _ h₂).1⟩,(ab.1 _ h₁).2,(ab.1 _ h₂).2⟩
  refine ⟨fun i hi => ⟨(gr _ hi).1,rank_bound (gr _ hi).2.1,rank_bound (gr _ hi).2.2⟩,?_,?_⟩
  · intro i hi j hj eq ne
    rcases h.rise i hi j hj eq ne with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨before (gr _ hi).2.1 x,before (gr _ hi).2.2 y⟩
    exact .inr ⟨before (gr _ hj).2.1 x,before (gr _ hj).2.2 y⟩
  intro i hi j hj p hp q hq gij gpq lt xip yip xjq yjq
  exact h.fix i hi j hj p hp q hq gij gpq (fun e => Nat.ne_of_lt lt (congrArg _ e))
    (Prod.ext (rank_exact (gr _ hi).2.1 (gr _ hp).2.1 xip)
      (rank_exact (gr _ hi).2.2 (gr _ hp).2.2 yip))
    (Prod.ext (rank_exact (gr _ hj).2.1 (gr _ hq).2.1 xjq)
      (rank_exact (gr _ hj).2.2 (gr _ hq).2.2 yjq))

omit [LE V] [Std.IsLinearOrder V] [Std.LawfulOrderLT V] in
theorem Web.restrict {t' : List E} (h : Web t a b c) (sub : t' ⊆ t) : Web t' a b c := by
  have q : cross t' c ⊆ cross t c := by
    intro i hi
    obtain ⟨m,e⟩ := select_in hi
    have g := mem_box.mp m
    exact selected.mpr ⟨mem_box.mpr ⟨sub g.1,sub g.2⟩,e⟩
  exact ⟨fun i hi j hj => h.rise i (q hi) j (q hj),
    fun i hi j hj p hp u hu => h.fix i (q hi) j (q hj) p (q hp) u (q hu)⟩

theorem Web.sparse (h : Web t a b c) (ab : Simple s t a b) (nd : t.Nodup) (pl : 0 < L) :
    Sparse s t a b c L (threshold L) := by
  intro l _ wide
  let T := select t (fun e => a e ∈ l ∧ b e ∈ l ∧ c e ∈ l)
  have sub : T.Sublist t := List.filter_sublist
  have simp' : Simple l T a b :=
    ⟨fun i hi => ⟨(select_in hi).2.1,(select_in hi).2.2.1⟩,
      fun i hi j hj => ab.2 i (sub.subset hi) j (sub.subset hj)⟩
  exact Palette.restrict simp' (sub.nodup nd) (fun _ h => (select_in h).2.2.2)
    ((h.restrict sub.subset).graphs simp') pl wide

open Lean.Grind Aperture101 CapVal101 CapViewAD101
open CapAD101 (Quad edges)
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

variable {I : Type}

theorem curved (bar : Barrier I K) (cage : Cages I K) (cp : Supremum K)
    (D : Nat) (hd : 0 < D) :
    ∃ J : Nat, 0 < J ∧ ∀ R : K, 0 < R → ∃ ε : K, 0 < ε ∧
      ∀ {s : List I} {t : List (Quad I)} {x y : I → K} {Z : Quad I → K × K},
        J ≤ s.length → s.length*s.length ≤ D*t.length → FrameGraph s t (point x y) →
        ThinLines s (point x y) → Shines t x y Z → Gap dots t x →
        (∀ i ∈ s, Box R (x i)) →
        ∀ {W F : Type} [LE W] [LT W] [Std.IsLinearOrder W] [Std.LawfulOrderLT W]
          (angle : I → W) (q : Quad I → F) (A B C : F → W),
          (∀ i ∈ t, angle i.a = A (q i)) → (∀ i ∈ t, angle i.b = B (q i)) →
          (∀ i ∈ t, angle i.c = C (q i)) →
          Simple (vals s angle) (vals t q) A B → Simple (vals s angle) (vals t q) B C →
          Simple (vals s angle) (vals t q) C A →
          Web (vals t q) A B C →
          ∃ e ∈ t, ∃ f ∈ t, q e = q f ∧ ¬ Box ε (ratio dots x e - ratio dots x f) := by

  obtain ⟨J,hJ,u⟩ := separated bar cage cp D (threshold (8*D)) hd
  refine ⟨J,hJ,?_⟩
  intro R hR
  obtain ⟨ε,hε,b⟩ := u R hR
  refine ⟨ε,hε,?_⟩
  intro s t x y Z sz den gr thin sh gap bd W F _ _ _ _ angle q A B C ha hb hc ab bc ca web
  exact b sz den gr thin sh gap bd angle q A B C ha hb hc ab bc ca
    (web.sparse ab (clean _) (by omega))

end
end Array101.Abel.Palette
#print axioms Array101.Abel.Palette.Web.sparse
#print axioms Array101.Abel.Palette.curved
