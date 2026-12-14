import AperturePin101
/- A finite set of rows. A,B,C,D are ordered in the second coordinate chart only. -/
namespace Aperture101
open Lean.Grind Classical
attribute [local instance] Ring.intCast Semiring.natCast
universe u v w
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 700000

structure Row (V : Type v) (E : Type w) where
  A : E → V
  B : E → V
  C : E → V
  D : E → V

variable {V : Type v} {E : Type w} {r : Row V E} {s : List V} {t : List E}

def Ground (r : Row V E) (s : List V) (t : List E) : Prop :=
  ∀ e ∈ t, r.A e ∈ s ∧ r.B e ∈ s ∧ r.C e ∈ s ∧ r.D e ∈ s

def Gap (r : Row V E) (t : List E) (x : V → K) : Prop :=
  ∀ e ∈ t, ∀ f ∈ t, x (r.A e) + 1 ≤ x (r.B f) ∧
    x (r.B e) + 1 ≤ x (r.C f) ∧ x (r.C e) + 1 ≤ x (r.D f)

def On (x y : V → K) (l : K × K) (i : V) := y i = l.1*x i + l.2
def Spread (s : List V) (x y : V → K) := ∀ l, ∃ i ∈ s, ¬On x y l i

def Cross (x y : V → K) (i j k : V) :=
  (y k - y i)*(x j - x i) = (x k - x i)*(y j - y i)

def Flat (r : Row V E) (t : List E) (x y : V → K) := ∀ e ∈ t,
  Cross x y (r.A e) (r.B e) (r.C e) ∧ Cross x y (r.A e) (r.B e) (r.D e)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem Cross.of_on {x y : V → K} {u : K × K} {i j k : V}
    (a : On x y u i) (b : On x y u j) (c : On x y u k) : Cross x y i j k := by
  unfold On at *
  unfold Cross
  rw [a,b,c]; grind

theorem extreme (h : V → K) (s : List V) :
    ∃ b : K, 0 ≤ b ∧ (∀ i ∈ s, Box b (h i)) ∧ (b = 0 ∨ ∃ j ∈ s, h j = b ∨ h j = -b) := by
  induction s with
  | nil => exact ⟨0, by grind, by simp, .inl rfl⟩
  | cons i s ih =>
    obtain ⟨b,bp,u,o⟩ := ih
    by_cases hi : Box b (h i)
    · refine ⟨b,bp,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact hi
        · exact u _ m
      · rcases o with eq|⟨j,hj,h⟩
        · exact .inl eq
        · exact .inr ⟨j,by simp [hj],h⟩
    · have pos : ∃ c, b ≤ c ∧ (h i = c ∨ h i = -c) := by
        unfold Box at hi
        by_cases h1 : h i ≤ b
        · exact ⟨-h i,by grind,.inr (by grind)⟩
        · exact ⟨h i,by grind,.inl rfl⟩
      obtain ⟨c,bc,hc⟩ := pos
      refine ⟨c,by grind,?_,.inr ⟨i,by simp,hc⟩⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|m
      · unfold Box; grind
      · exact (u _ m).widen bc

theorem rescale {x y : V → K} (fl : Flat r t x y) (sp : Spread s x y)
    {i j : V} (ne : x i ≠ x j) :
    ∃ z, Flat r t x z ∧ z i = 0 ∧ z j = 0 ∧ (∀ k ∈ s, Box 1 (z k)) ∧
      ∃ k ∈ s, z k = 1 ∨ z k = -1 := by
  let u := (y i - y j) / (x i - x j)
  have uy : u * (x i - x j) = y i - y j := Field.div_mul_cancel (by grind)
  let v := y i - u*x i
  let h := fun k => y k - (u*x k + v)
  obtain ⟨b,bp,all,ex⟩ := extreme h s
  have bp' : 0 < b := by
    obtain ⟨k,hk,hno⟩ := sp (u,v)
    have ub := all k hk
    have hn : h k ≠ 0 := by
      unfold h
      unfold On at hno
      dsimp at hno; grind
    unfold Box at ub; grind
  obtain ⟨c,cp,cb⟩ := scale_down bp' OrderedRing.zero_lt_one
  refine ⟨fun k => c*h k,?_,?_,?_,?_,?_⟩
  · have go (a q m : V) (hhh : Cross x y a q m) :
        Cross x (fun k => c*h k) a q m := by
      unfold Cross at *
      unfold h
      grind
    intro e he
    exact ⟨go _ _ _ (fl e he).1,go _ _ _ (fl e he).2⟩
  · unfold h v; grind
  · unfold h v; grind
  · intro k hk
    obtain ⟨l,u'⟩ := all k hk
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left l (Std.le_of_lt cp)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left u' (Std.le_of_lt cp)
    unfold Box; grind
  · rcases ex with eq|⟨k,hk,q⟩
    · grind
    · exact ⟨k,hk,by grind⟩

theorem project (s : List V) (x y : V → K) :
    ∃ u, ∀ i ∈ s, ∀ j ∈ s, u*x i+y i = u*x j+y j → x i = x j ∧ y i = y j := by
  let p := s.flatMap fun i => s.map fun j => (i,j)
  let g := fun k : V × V => (y k.2 - y k.1) / (x k.1 - x k.2)
  obtain ⟨b,_,bound,_⟩ := extreme g p
  refine ⟨b+1,?_⟩
  intro i hi j hj eq
  by_cases w : x i = x j
  · rw [w] at eq; exact ⟨w,by grind⟩
  · have mem : (i,j) ∈ p :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
    have hh := (bound (i,j) mem).2
    have de : g (i,j) * (x i - x j) = y j - y i := Field.div_mul_cancel (by grind)
    have z : (b+1-g (i,j)) * (x i - x j) = 0 := by grind
    have a : b+1-g (i,j) ≠ 0 := by grind
    have b' : x i - x j ≠ 0 := by grind
    grind

def CodeSheet (r : Row V E) (s : List V) (t : List E) (K : Type u)
    [Field K] [LE K] : Prop :=
  ∃ (x y : V → K) (l : E → K × K) (p q z : V → K),
    Gap r t x ∧ Spread s x y ∧ (∀ e ∈ t, On x y (l e) (r.A e) ∧ On x y (l e) (r.B e) ∧
      On x y (l e) (r.C e) ∧ On x y (l e) (r.D e)) ∧
    (∀ e ∈ t, p (r.A e) + q (r.B e) = z (r.C e)) ∧
    (∀ e ∈ t, ∀ f ∈ t, r.A e = r.A f → z (r.C e) = z (r.C f) → l e = l f)

theorem sheet (hs : Ground r s t) {x y : V → K} (gap : Gap r t x) (sp : Spread s x y)
    (fl : Flat r t x y) (a : K)
    (ratio : ∀ e ∈ t, x (r.C e) - x (r.A e) = a*(x (r.B e)-x (r.A e))) :
    CodeSheet r s t K := by
  let m := fun e => (y (r.B e)-y (r.A e))/(x (r.B e)-x (r.A e))
  let l := fun e => (m e,y (r.A e)-m e*x (r.A e))
  have dm (e) (he : e ∈ t) : m e * (x (r.B e)-x (r.A e)) = y (r.B e)-y (r.A e) := by
    have := (gap e he e he).1
    exact Field.div_mul_cancel (by grind)
  have inc (e) (he : e ∈ t) :
      On x y (l e) (r.A e) ∧ On x y (l e) (r.B e) ∧
      On x y (l e) (r.C e) ∧ On x y (l e) (r.D e) := by
    have hh := dm e he
    have go (k : V) (u : Cross x y (r.A e) (r.B e) k) : On x y (l e) k := by
      have := (gap e he e he).1
      unfold Cross at u
      unfold On
      dsimp only [l]
      have ne : x (r.B e)-x (r.A e) ≠ 0 := by grind
      have ze : (y k - (m e*x k + (y (r.A e)-m e*x (r.A e)))) *
          (x (r.B e) - x (r.A e)) = 0 := by grind
      grind
    refine ⟨?_,?_,go _ (fl e he).1,go _ (fl e he).2⟩
    · unfold On; dsimp only [l]; grind
    · unfold On; dsimp only [l]; grind
  obtain ⟨u,hu⟩ := project s x y
  let z := fun i => u*x i+y i
  refine ⟨x,y,l,fun i => (1-a)*z i,fun i => a*z i,z,gap,sp,inc,?_,?_⟩
  · intro e he
    obtain ⟨aa,bb,cc,_⟩ := inc e he
    have rr := ratio e he
    dsimp only [z]
    unfold On at aa bb cc
    rw [aa,bb,cc]
    grind
  · intro e he f hf same eq
    obtain ⟨xc,yc⟩ := hu _ (hs e he).2.2.1 _ (hs f hf).2.2.1 eq
    obtain ⟨a1,_,c1,_⟩ := inc e he
    obtain ⟨a2,_,c2,_⟩ := inc f hf
    unfold On at a1 a2 c1 c2
    rw [← same] at a2
    rw [← xc, ← yc] at c2
    have re := gap e he e he
    have ne : x (r.C e)-x (r.A e) ≠ 0 := by grind
    have ze : ((l e).1 - (l f).1)*(x (r.C e)-x (r.A e)) = 0 := by grind
    have eq' : (l e).1 = (l f).1 := by grind
    exact Prod.ext eq' (by rw [eq'] at a1; grind)

end Aperture101
