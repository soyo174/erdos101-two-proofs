import HolonomyRank101
import SliceBase101

/-! Ordered-field bridge for the chamber interface. Finite slicing = the supplied
SliceBase101. No analytic compactness, LUB, or assumption on large configurations.
The constants here are 4 times tighter because no outside guards are requested. -/
namespace Entry101
open Lean.Grind Classical CapFence101 CapVal101 CapViewAD101
open Aperture101.Net (dots Shines)
open Array101.Hol.Physical (Cages Outer sides)
open CapAD101 (Quad)
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxHeartbeats 800000
variable {V K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
  {s : List V} {t : List (Quad V)} {x y : V → K} {z : Quad V → K × K}
  {d m n : Nat}

private def blend (u : K) (p q : K × K) : K × K :=
  ((1-u)*p.1+u*q.1,(1-u)*p.2+u*q.2)

private theorem avg {u a b : K} (hl : 0 ≤ u) (hr : u ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < (1-u)*a+u*b := by
  have p := OrderedRing.mul_nonneg (by grind : 0 ≤ 1-u) (by grind : 0 ≤ a)
  by_cases v : 0 < u
  · have q := OrderedRing.mul_pos v hb
    grind
  have : u = 0 := by grind
  subst u
  grind

private theorem convex {L l : List V} {F : V → Line K} {v p q : K × K} {r u : K}
    (reg : Regular L F r v) (sub : l ⊆ L)
    (hp : chamber F r v l p) (hq : chamber F r v l q) (lo : 0 ≤ u) (hi : u ≤ 1) :
    chamber F r v l (blend u p q) := by
  obtain ⟨a,b,near,h₁,h₂,h₃⟩ := hp
  rw [near.chamber_eq reg sub] at hq ⊢
  obtain ⟨g₁,g₂,g₃⟩ := hq
  refine ⟨?_,?_,?_⟩
  · have q := avg lo hi (by grind : 0 < p.2 - ev a p.1) (by grind : 0 < q.2 - ev a q.1)
    unfold ev at q
    simp only [blend,ev]
    grind
  · have q := avg lo hi (by grind : 0 < ev b p.1 - p.2) (by grind : 0 < ev b q.1 - q.2)
    unfold ev at q
    simp only [blend,ev]
    grind
  intro i hi'
  have w := avg lo hi (h₃ i hi') (g₃ i hi')
  unfold ev at w
  simp only [blend,ev]
  grind

private theorem zero {a b : K} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ u : K, 0 ≤ u ∧ u ≤ 1 ∧ (1-u)*a+u*b = 0 := by
  by_cases n : a = 0
  · exact ⟨0,by grind,by grind,by grind⟩
  have v : 0 < b-a := by grind
  let u := -a/(b-a)
  have eq : u*(b-a) = -a := Field.div_mul_cancel (by grind)
  refine ⟨u,?_,?_,by grind⟩
  · apply Classical.byContradiction
    intro hn
    have w := OrderedRing.mul_pos (by grind : 0 < -u) v
    grind
  · apply Classical.byContradiction
    intro hn
    have w := OrderedRing.mul_pos (by grind : 0 < u-1) v
    grind

private theorem crossing {L l : List V} {w p q : K × K} {r t : K}
    (reg : Regular L (dual x y t) r w) (sub : l ⊆ L)
    (hp : chamber (dual x y t) r w l (shift t p))
    (hq : chamber (dual x y t) r w l (shift t q))
    {i : V} (np : 1-x i*t ≠ 0)
    (le : y i ≤ p.1*x i+p.2) (ge : q.1*x i+q.2 ≤ y i) :
    enters (dual x y t) r w i l = true := by
  obtain ⟨u,a,b,h⟩ := zero (by grind : y i - (p.1*x i+p.2) ≤ 0)
    (by grind : 0 ≤ y i - (q.1*x i+q.2))
  apply (enters_iff _ _ _ _ _).mpr
  refine ⟨shift t (blend u p q),?_,(through_iff _ _ _).mp
    ((dual_through (y:=y) np _).mpr ?_)⟩
  · have eq : shift t (blend u p q) = blend u (shift t p) (shift t q) := by
      apply Prod.ext <;> simp only [blend,shift] <;> grind
    rw [eq]
    exact convex reg sub hp hq a b
  simp only [blend]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem graph_four {l : List V} (tn : ThinLines s (point x y))
    (nd : l.Nodup) (sub : l ⊆ s) {a b : K} (eq : ∀ i ∈ l, y i = a*x i + b) :
    l.length ≤ 4 := by
  cases l with
  | nil => simp
  | cons i l =>
    cases l with
    | nil => simp
    | cons j l =>
      have hi : i ∈ i::j::l := by simp
      have hj : j ∈ i::j::l := by simp
      have ne : i ≠ j := by intro h; exact (List.nodup_cons.mp nd).1 (by rw [h];simp)
      have q := tn i (sub hi) j (sub hj) ne
      rw [pop_filter] at q
      refine Nat.le_trans (nd.length_le_of_subset ?_) q
      intro p hp
      apply List.mem_filter.mpr
      refine ⟨sub hp,_root_.decide_eq_true ?_⟩
      rw [coord_expr,eq _ hp,eq _ hi,eq _ hj]
      grind

theorem rich (g : FrameGraph s t (point x y)) (tn : ThinLines s (point x y))
    (sh : Shines t x y z) (dense : s.length^2 ≤ d*t.length)
    (hm : 16 ≤ m) (hl : m ≤ s.length) :
    ∃ (u : List V) (l : List (Quad V)), u.Sublist s ∧ l.Sublist t ∧
      FrameGraph u l (point x y) ∧ ThinLines u (point x y) ∧ u.length ≤ 16*m ∧
      m^2 ≤ 6*d*l.length ∧ u.length^2 ≤ 1536*d*l.length ∧ Outer s u l x y z := by
  have hp : 0 < t.length := by
    by_cases h : t.length = 0
    · rw [h,Nat.mul_zero] at dense
      have h₀ := Nat.le_mul_self s.length
      rw [Nat.pow_two] at dense
      omega
    omega
  have sat (e : Quad V) (_ : e ∈ t) :
      (s.filter fun i => decide (y i = (z e).1*x i+(z e).2)).length ≤ 4 := by
    apply graph_four tn (g.nv.filter _) List.filter_sublist.subset
      (a:=(z e).1) (b:=(z e).2)
    intro i hi
    exact _root_.of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨l,ls,_,size,u,r,f,o,ho,fs,np,fit,reg,inside⟩ := zone s x y t z m hm hl hp sat
  let p := fun i => enters (dual x y u) r (shift u (z o)) i f
  have cross {e a : Quad V} (he : e ∈ l) (ha : a ∈ l) {i : V} (hi : i ∈ s)
      (l₁ : y i ≤ (z e).1*x i+(z e).2) (h₂ : (z a).1*x i+(z a).2 ≤ y i) : p i = true :=
    crossing (reg o (ls.subset ho)) fs (inside e he) (inside a ha) (np i hi) l₁ h₂
  have frame : FrameGraph (s.filter p) l (point x y) := by
    apply g.restrict List.filter_sublist ls
    intro e he
    have v := g.g.vertices e (ls.subset he)
    have sel {i : V} (hi : i ∈ s) (h : (CapBall101.convert e).Uses i) : i ∈ s.filter p := by
      have eq := sh e (ls.subset he) i h
      exact List.mem_filter.mpr ⟨hi,cross he he hi (by grind) (by grind)⟩
    exact ⟨sel v.1 (.inl rfl),sel v.2.1 (.inr (.inl rfl)),
      sel v.2.2.1 (.inr (.inr (.inl rfl))),sel v.2.2.2 (.inr (.inr (.inr rfl)))⟩
  have big : m^2 ≤ 6*d*l.length := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have b := Nat.mul_le_mul_right l.length (Nat.mul_le_mul_left 6 dense)
    grind
  refine ⟨s.filter p,l,List.filter_sublist,ls,frame,?_,fit,big,?_,?_⟩
  · intro i hi j hj ij
    exact Nat.le_trans (CapAD101.mass_subset frame.nv List.filter_sublist.subset _)
      (tn i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1 ij)
  · have sm := Nat.pow_le_pow_left fit 2
    change (s.filter p).length^2 ≤ (16*m)^2 at sm
    grind
  intro i hi hn e he a ha a₁
  apply Classical.byContradiction
  intro no
  exact hn (List.mem_filter.mpr ⟨hi,cross he ha hi a₁ (by grind)⟩)

/-- The actual Cages interface, with no real-adapter premise. -/
theorem cages (V K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] : Cages V K := by
  intro s t x y z m d g tn sh dense hm hl
  obtain ⟨u,l,a,b,r,c,h,v,q,w⟩ := rich g tn sh dense hm hl
  have k := Nat.le_trans v (Nat.mul_le_mul_left _ (sides r).2.2)
  exact ⟨u,l,a,b,r,c,h,Nat.le_trans k (Nat.mul_le_mul_right _ (by omega : 6*d ≤ 24*d)),
    Nat.le_trans q (Nat.mul_le_mul_right _ (by omega : 1536*d ≤ 6144*d)),w⟩

end Entry101

#print axioms Entry101.cages

