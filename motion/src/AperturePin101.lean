import Std
/- Independent finite-box closure. The least-upper-bound property is the only completeness input. -/
namespace Aperture101
open Lean.Grind Classical
attribute [local instance] Ring.intCast Semiring.natCast
universe u v w
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
set_option maxHeartbeats 700000

def Supremum (K : Type u) [LE K] : Prop :=
  ∀ p : K → Prop, (∃ z, p z) → (∃ b, ∀ z, p z → z ≤ b) →
    ∃ s, (∀ z, p z → z ≤ s) ∧ (∀ b, (∀ z, p z → z ≤ b) → s ≤ b)

def Box (ε t : K) := -ε ≤ t ∧ t ≤ ε

theorem Box.widen {ε t δ : K} (p : Box ε t) (e : ε ≤ δ) : Box δ t := by
  unfold Box at *; grind

theorem small {x y : K} (p : 0 < x) (q : 0 < y) :
    ∃ z : K, 0 < z ∧ z ≤ x ∧ z ≤ y := by
  by_cases h : x ≤ y
  · exact ⟨x, p, by grind, h⟩
  · exact ⟨y, q, by grind, by grind⟩

variable {I : Type v} {P : K → (I → K) → Prop}

def Pinned (P : K → (I → K) → Prop) (S : List I) (a : I → K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ x, P ε x ∧ ∀ i ∈ S, Box ε (x i - a i)

/-- The pinning inductively enforces one extra coordinate without assuming sequential
compactness. Its candidate is the supremum of cofinal coordinate lower bounds. -/
theorem pin (complete : Supremum K)
    (mono : ∀ ε δ : K, 0 < ε → ε ≤ δ → ∀ x, P ε x → P δ x)
    (exists₀ : ∀ ε : K, 0 < ε → ∃ x, P ε x)
    (S : List I) (R : K)
    (bound : ∀ ε : K, 0 < ε → ∀ x, P ε x → ∀ i ∈ S, Box R (x i)) :
    ∃ a, Pinned P S a := by
  induction S with
  | nil =>
    refine ⟨fun _ => 0, fun ε hp => ?_⟩
    obtain ⟨x,hx⟩ := exists₀ ε hp
    exact ⟨x,hx,by simp⟩
  | cons i S ih =>
    obtain ⟨a,ha⟩ := ih (fun ε hp x hx j hj => bound ε hp x hx j (by simp [hj]))
    let A := fun z : K => ∀ ε : K, 0 < ε →
      ∃ x, P ε x ∧ (∀ j ∈ S, Box ε (x j - a j)) ∧ z ≤ x i
    have low : A (-R) := by
      intro ε hp
      obtain ⟨x,hx,t⟩ := ha ε hp
      exact ⟨x,hx,t,(bound ε hp x hx i (by simp)).1⟩
    have high : ∀ z, A z → z ≤ R := by
      intro z hz
      obtain ⟨x,hx,_,u⟩ := hz 1 OrderedRing.zero_lt_one
      exact Std.le_trans u (bound 1 OrderedRing.zero_lt_one x hx i (by simp)).2
    obtain ⟨s,top,least⟩ := complete A ⟨-R,low⟩ ⟨R,high⟩
    refine ⟨fun j => if j = i then s else a j, fun ε hp => ?_⟩
    have near : ∃ z, A z ∧ s - ε ≤ z := by
      apply Classical.byContradiction
      intro notNear
      have hh := least (s - ε) (by
        intro z hz
        by_cases h : s - ε ≤ z
        · exact (notNear ⟨z,hz,h⟩).elim
        · grind)
      grind
    obtain ⟨z,hz,hzs⟩ := near
    have bad : ∃ δ, 0 < δ ∧ ¬ ∃ x, P δ x ∧ (∀ j ∈ S, Box δ (x j - a j)) ∧ s+ε ≤ x i := by
      apply Classical.byContradiction
      intro notBad
      have hh : A (s + ε) := by
        intro δ hd
        apply Classical.byContradiction
        intro fail
        exact notBad ⟨δ,hd,fail⟩
      have := top _ hh
      grind
    obtain ⟨δ,hd,hu⟩ := bad
    obtain ⟨t,ht,te,td⟩ := small hp hd
    obtain ⟨x,hx,q,w⟩ := hz t ht
    have cl : Box ε (x i - s) := by
      have hi : ¬ s+ε ≤ x i := fun h =>
        hu ⟨x,mono t δ ht td x hx,fun j hj => (q j hj).widen td,h⟩
      unfold Box; grind
    refine ⟨x,mono t ε ht te x hx,?_⟩
    intro j hj
    by_cases e : j = i
    · subst j; simpa using cl
    · simp only [if_neg e]; exact (q j (by simpa [e] using hj)).widen te

variable {a : I → K} {S : List I} {f g : (I → K) → K}
def Smooth (S : List I) (a : I → K) (f : (I → K) → K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧ ∀ x : I → K,
   (∀ i ∈ S, Box δ (x i - a i)) → Box ε (f x - f a)

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coord {i : I} (m : i ∈ S) : Smooth S a (fun x => x i) :=
  fun ε ep => ⟨ε,ep,fun _ q => q i m⟩

theorem constant (c : K) : Smooth S a (fun _ => c) := by
  exact fun ε ep => ⟨ε,ep,fun _ _ => by unfold Box; grind⟩

theorem scale_down {t w : K} (tw : 0 < w) (tt : 0 < t) :
    ∃ δ, 0 < δ ∧ δ * w = t := by
  have eq : t / w * w = t := Field.div_mul_cancel (by grind)
  refine ⟨t / w, ?_, eq⟩
  by_cases ge : t / w ≤ 0
  · have := OrderedRing.mul_le_mul_of_nonneg_right ge (Std.le_of_lt tw); grind
  · grind

theorem Smooth.sub (hf : Smooth S a f) (hg : Smooth S a g) :
    Smooth S a (fun x => f x - g x) := by
  intro ε ep
  obtain ⟨d,dp,d2⟩ := scale_down (w:=2) (by grind) ep
  obtain ⟨v,vp,vh⟩ := hf d dp
  obtain ⟨w,wp,wh⟩ := hg d dp
  obtain ⟨b,bp,bv,bw⟩ := small vp wp
  refine ⟨b,bp,?_⟩
  intro x hx
  have h := vh x (fun i hi => (hx i hi).widen bv)
  have k := wh x (fun i hi => (hx i hi).widen bw)
  unfold Box at *; grind

theorem Box.prod {d b x y : K} (p : Box d x) (q : Box b y) : Box (d*b) (x*y) := by
  unfold Box at *
  obtain ⟨p₁,p₂⟩ := p
  obtain ⟨q₁,q₂⟩ := q
  have l := OrderedRing.mul_le_mul_of_nonneg_right q₁ (c:=d) (by grind)
  have r := OrderedRing.mul_le_mul_of_nonneg_right q₂ (c:=d) (by grind)
  by_cases sign : 0 ≤ y
  · have v := OrderedRing.mul_le_mul_of_nonneg_right p₁ sign
    have w := OrderedRing.mul_le_mul_of_nonneg_right p₂ sign; grind
  · have v := OrderedRing.mul_le_mul_of_nonneg_right p₁ (c:= -y) (by grind)
    have w := OrderedRing.mul_le_mul_of_nonneg_right p₂ (c:= -y) (by grind); grind

theorem cap (x y : K) : ∃ b : K, 0 < b ∧ Box b x ∧ Box b y := by
  by_cases p : 0 ≤ x
  · by_cases q : 0 ≤ y
    · exact ⟨x+y+1,by unfold Box;grind⟩
    · exact ⟨x-y+1,by unfold Box;grind⟩
  · by_cases q : 0 ≤ y
    · exact ⟨y-x+1,by unfold Box;grind⟩
    · exact ⟨1-x-y,by unfold Box;grind⟩

theorem Smooth.mul (hf : Smooth S a f) (hg : Smooth S a g) :
    Smooth S a (fun x => f x * g x) := by
  intro ε ep
  obtain ⟨b,bp,bc,bd⟩ := cap (f a) (g a)
  obtain ⟨d,dp,d2⟩ := scale_down (w:=2*b+1) (by grind) ep
  obtain ⟨w,wp,wd,w1⟩ := small dp OrderedRing.zero_lt_one
  obtain ⟨v,vp,vh⟩ := hf w wp
  obtain ⟨u,up,uh⟩ := hg w wp
  obtain ⟨t,tp,tv,tu⟩ := small vp up
  refine ⟨t,tp,?_⟩
  intro x hx
  have h := vh x (fun i hi => (hx i hi).widen tv)
  have k := uh x (fun i hi => (hx i hi).widen tu)
  have p := (h.widen wd).prod (show Box (b+1) (g x) by unfold Box at *; grind)
  have q := (k.widen wd).prod bc
  unfold Box at *; grind

theorem Pinned.le (ha : Pinned P S a) (hf : Smooth S a f)
    (lo : ∀ ε, 0 < ε → ∀ x, P ε x → f x ≤ ε) : f a ≤ 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,dp,d3⟩ := scale_down (w:=3) (t:=f a) (by grind) (by grind)
  obtain ⟨v,vp,vh⟩ := hf d dp
  obtain ⟨u,up,uv,ud⟩ := small vp dp
  obtain ⟨x,hx,close⟩ := ha u up
  have h := vh x (fun i hi => (close i hi).widen uv)
  have k := lo u up x hx
  unfold Box at *; grind

theorem Pinned.equal (ha : Pinned P S a) (hf : Smooth S a f) (hg : Smooth S a g)
    (lo : ∀ ε, 0 < ε → ∀ x, P ε x → Box ε (f x - g x)) : f a = g a := by
  have h := ha.le (hf.sub hg) (fun ε hp x hx => (lo ε hp x hx).2)
  have k := ha.le (hg.sub hf) (fun ε hp x hx => by have := (lo ε hp x hx).1; grind)
  grind

end Aperture101
