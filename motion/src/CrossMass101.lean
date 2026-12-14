import Geometry101
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt

/-! Finite bisection and concentration for ordered groups. -/

/- A finite simultaneous bisection, by two lower medians of slopes. -/
namespace Split101
open Classical Coincide101
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} {S T : Finset V} {x y : V → ℝ}

def Median (S : Finset V) (f : V → ℝ) (z : ℝ) :=
  2*(S.filter fun i => f i < z).card < S.card ∧ S.card ≤ 2*(S.filter fun i => f i ≤ z).card

theorem median (pos : S.Nonempty) (f : V → ℝ) : ∃ i ∈ S, Median S f (f i) := by
  let R := S.filter fun k => S.card ≤ 2*(S.filter fun i => f i ≤ f k).card
  have nz : R.Nonempty := by
    obtain ⟨k,hk,h⟩ := S.exists_max_image f pos
    exact ⟨k,Finset.mem_filter.mpr ⟨hk,by rw [Finset.filter_true_of_mem h];omega⟩⟩
  obtain ⟨i,hi,z⟩ := R.exists_min_image f nz
  obtain ⟨p,q⟩ := Finset.mem_filter.mp hi
  refine ⟨i,p,?_,q⟩
  let U := S.filter (fun j => f j < f i)
  by_contra! big
  have a : U.Nonempty := Finset.card_pos.mp (by
    change S.card ≤ 2*U.card at big
    have h := Finset.card_pos.mpr pos
    omega)
  obtain ⟨j,hj,h⟩ := U.exists_max_image f a
  have sub : U ⊆ S.filter (fun k => f k ≤ f j) :=
    fun k kU => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp kU).1,h k kU⟩
  have mem : j ∈ R := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
    big.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))⟩
  exact (Finset.mem_filter.mp hj).2.not_ge (z j mem)

theorem transport {f g : V → ℝ} {a b : ℝ} (p : Median T f a) (q : Median T g b)
    (sub : ∀ i ∈ T, f i ≤ a → g i < a) : b < a := by
  by_contra! le
  have h : (T.filter fun i => f i ≤ a) ⊆ T.filter fun i => g i < b := by
    intro i hi
    obtain ⟨m,n⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨m,(sub i m n).trans_le le⟩
  exact q.1.not_ge (p.2.trans (Nat.mul_le_mul_left _ (Finset.card_le_card h)))

def res (x y : V → ℝ) (m b : ℝ) (i : V) := y i - (m*x i+b)

def Halves (S : Finset V) (f : V → ℝ) :=
  2*(S.filter fun i => f i < 0).card ≤ S.card ∧ 2*(S.filter fun i => 0 < f i).card ≤ S.card

theorem bounds {f : V → ℝ} {a : ℝ} (p : Median S f a) :
    2*(S.filter fun i => f i < a).card ≤ S.card ∧
    2*(S.filter fun i => a < f i).card ≤ S.card := by
  have r := Finset.card_filter_add_card_filter_not (s:=S) (fun i => f i ≤ a)
  simp only [not_le] at r
  exact ⟨p.1.le,by have h := p.2;omega⟩

/-- The line through the median row, with that row's median slope, bisects
both sets even if some of the labelled points have identical coordinates. -/
theorem bisect (s : S.Nonempty) (t : T.Nonempty)
    (apart : ∀ i ∈ S, ∀ j ∈ T, x i < x j) :
    ∃ m b : ℝ, (∃ i ∈ S, y i = m*x i+b) ∧ (∃ j ∈ T, y j = m*x j+b) ∧
      Halves S (res x y m b) ∧ Halves T (res x y m b) := by
  let r := fun i j => (y j - y i)/(x j - x i)
  choose z hz good using (fun i => median t (r i))
  let m := fun i => r i (z i)
  have hm (i) : Median T (r i) (m i) := good i
  obtain ⟨u,hu,h⟩ := median s m
  let b := y u - m u*x u
  have lo := bounds h
  have hi := bounds (hm u)
  have pos (i) (p : i ∈ S) (j) (q : j ∈ T) : 0 < x j-x i :=
    sub_pos.mpr (apart i p j q)
  refine ⟨m u,b,⟨u,hu,by dsimp [b];ring⟩,⟨z u,hz u,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have v : m u * (x (z u)-x u) = y (z u)-y u :=
      div_mul_cancel₀ _ (pos u hu _ (hz u)).ne'
    dsimp [b]
    linarith only [v]
  · apply le_trans _ lo.2
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro i hi
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨p,?_⟩
    by_contra! le
    have sub : (T.filter fun j => r i j ≤ m i) ⊆ T.filter fun j => r u j < m u := by
        intro j hj
        obtain ⟨e,f⟩ := Finset.mem_filter.mp hj
        have l := (div_le_iff₀ (pos i p j e)).mp (f.trans le)
        refine Finset.mem_filter.mpr ⟨e,(div_lt_iff₀ (pos u hu j e)).mpr ?_⟩
        unfold res at q
        dsimp [b] at q
        linarith only [l,q]
    exact (hm u).1.not_ge ((hm i).2.trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))
  · apply le_trans _ lo.1
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro i hi
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨p,transport (hm u) (hm i) ?_⟩
    intro j e f
    have l := (div_le_iff₀ (pos u hu j e)).mp f
    apply (div_lt_iff₀ (pos i p j e)).mpr
    unfold res at q
    dsimp [b] at q
    linarith only [l,q]
  · apply le_trans _ hi.1
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro j hj
    obtain ⟨e,f⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨e,(div_lt_iff₀ (pos u hu j e)).mpr ?_⟩
    unfold res at f
    dsimp [b] at f
    linarith only [f]
  · apply le_trans _ hi.2
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro j hj
    obtain ⟨e,f⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨e,(lt_div_iff₀ (pos u hu j e)).mpr ?_⟩
    unfold res at f
    dsimp [b] at f
    linarith only [f]

theorem signs {f : V → ℝ} (h : Halves S f) :
    |∑ i ∈ S, sgn (f i)| ≤ (S.card:ℝ)/2 := by
  have k : (∑ i ∈ S, sgn (f i)) =
      ((S.filter fun i => 0 < f i).card:ℝ) - ((S.filter fun i => f i < 0).card:ℝ) := by
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold sgn
    split_ifs <;> linarith
  have l : 2*((S.filter fun i => f i < 0).card:ℝ) ≤ S.card := by exact_mod_cast h.1
  have r : 2*((S.filter fun i => 0 < f i).card:ℝ) ≤ S.card := by exact_mod_cast h.2
  rw [k,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (S.filter fun i => f i < 0).card,
    Nat.cast_nonneg (α:=ℝ) (S.filter fun i => 0 < f i).card]

end
end Split101
#print axioms Split101.bisect
#print axioms Split101.signs


/- An elementary transfer bound for complementary pairs. -/
namespace Split101
open Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I : Type} {L : Finset I} {P Q w : I → ℝ} {ε : ℝ}

structure Paired (L : Finset I) (P Q w : I → ℝ) : Prop where
  left : ∀ i ∈ L, 0 ≤ P i
  right : ∀ i ∈ L, 0 ≤ Q i
  ps : ∑ i ∈ L, P i = 1
  qs : ∑ i ∈ L, Q i = 1
  dom : ∀ i ∈ L, w i ^ 2 ≤ P i * Q i

theorem Paired.flip (h : Paired L P Q w) : Paired L Q P w :=
  ⟨h.right,h.left,h.qs,h.ps,fun i hi => (h.dom i hi).trans_eq (mul_comm _ _)⟩

private theorem one_error {p q a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : a^2 ≤ p*q) (ε : ℝ) :
    2*ε*|p-a| ≤ ε^2*p+(p+q)-2*a := by
  rcases hp.eq_or_lt with e|d
  · subst p
    have u : a = 0 := by nlinarith
    simpa [u] using hq
  have v : (p-a)^2 ≤ p*((p+q)-2*a) := by nlinarith
  have z := sq_nonneg (ε*p-|p-a|)
  rw [sub_sq,sq_abs,mul_pow] at z
  apply le_of_mul_le_mul_left _ d
  nlinarith only [z,v]

theorem Paired.upper (h : Paired L P Q w) : ∑ i ∈ L, w i ≤ 1 := by
  have a : (∑ i ∈ L, 2*w i) ≤ ∑ i ∈ L, (P i + Q i) := by
    apply Finset.sum_le_sum
    intro i hi
    have t := one_error (h.left i hi) (h.right i hi) (h.dom i hi) 0
    nlinarith
  rw [← Finset.mul_sum,Finset.sum_add_distrib,h.ps,h.qs] at a
  linarith

structure Full (L : Finset I) (w : I → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/200
  nonneg : ∀ i ∈ L, 0 ≤ w i
  rich : 1 - ε^2/2 ≤ ∑ i ∈ L, w i

theorem Paired.err (h : Paired L P Q w) (a : Full L w ε) :
    ∑ i ∈ L, |P i - w i| ≤ ε := by
  have r := Finset.sum_le_sum (s:=L) (fun i hi =>
    one_error (h.left i hi) (h.right i hi) (h.dom i hi) ε)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,h.ps,h.qs] at r
  apply le_of_mul_le_mul_left _ a.pos
  nlinarith only [r,a.rich]

theorem Paired.test (h : Paired L P Q w) (a : Full L w ε) (f : I → ℝ)
    (hf : ∀ i ∈ L, |f i| ≤ 1) :
    |(∑ i ∈ L, P i*f i) - (∑ i ∈ L, w i*f i)| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.err a))
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf i hi)

theorem Paired.atom (h : Paired L P Q w) (a : Full L w ε) {i : I} (hi : i ∈ L) :
    w i - ε ≤ P i := by
  have k := (Finset.single_le_sum (f:=fun j => |P j - w j|)
    (fun _ _ => abs_nonneg _) hi).trans (h.err a)
  have b := (abs_le.mp k).1
  linarith

/-- Normalized data for a role, with conditional sign and tie averages.
All ties refer to the same testing line. -/
structure Profile (I : Type) where
  p : I → ℝ
  s : I → ℝ
  z : I → ℝ
  side : ℝ
  on : ℝ
  base : ∀ l, 0 ≤ p l
  bound : ∀ l, |s l| ≤ 1
  zb : ∀ l, |z l| ≤ 1
  unit : |side| ≤ 1
  prob : 0 ≤ on

variable {A B C D : Profile I}

def mul (A B : Profile I) (l : I) := A.p l * B.p l

structure Pair (L : Finset I) (A B : Profile I) : Prop where
  mass : ∑ l ∈ L, mul A B l = 1
  sign : ∑ l ∈ L, mul A B l * (A.s l*B.s l) = A.side * B.side
  first : ∑ l ∈ L, mul A B l * A.z l = A.on
  last : ∑ l ∈ L, mul A B l * B.z l = B.on

theorem Pair.complement (h : Pair L A B) (g : Pair L C D)
    (hw : ∀ i ∈ L, w i ^ 2 ≤ mul A B i * mul C D i) :
    Paired L (mul A B) (mul C D) w :=
  ⟨fun i _ => mul_nonneg (A.base i) (B.base i),
    fun i _ => mul_nonneg (C.base i) (D.base i),h.mass,g.mass,hw⟩

theorem Pair.compare (h : Pair L A B) (d : Paired L (mul A B) Q w) (a : Full L w ε) :
    |A.side * B.side - ∑ i ∈ L, w i * (A.s i*B.s i)| ≤ ε ∧
    A.on ≤ (∑ i ∈ L, w i * A.z i) + ε ∧ B.on ≤ (∑ i ∈ L, w i * B.z i) + ε := by
  rw [← h.sign,← h.first,← h.last]
  refine ⟨d.test a _ (fun i _ => ?_),?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (B.bound i)).trans (A.bound i)
  · linarith only [(abs_le.mp (d.test a A.z (fun i _ => A.zb i))).2]
  · linarith only [(abs_le.mp (d.test a B.z (fun i _ => B.zb i))).2]

end
end Split101
#print axioms Split101.Paired.test
#print axioms Split101.Pair.compare


/- No probability infrastructure is required for the concentration step. -/
namespace Split101
open Classical
noncomputable section
set_option maxHeartbeats 2700000
variable {I : Type} {L : Finset I} {w : I → ℝ} {ε : ℝ} {A B C D : Profile I} {u : I}

structure Ordered (L : Finset I) (A B C D : Profile I) (w : I → ℝ) (u : I) : Prop where
  ab : Pair L A B
  cd : Pair L C D
  ac : Pair L A C
  bd : Pair L B D
  bc : Pair L B C
  ad : Pair L A D
  test : u ∈ L
  atA : A.p u = A.on
  atB : B.p u = B.on
  atC : C.p u = C.on
  atD : D.p u = D.on
  balancedA : |A.side| ≤ 1/2
  balancedB : |B.side| ≤ 1/2
  side : ∀ i ∈ L, 0 < w i → 1 - (if i = u then 1 else 0) ≤
    A.s i * C.s i + B.s i * C.s i - A.s i * B.s i
  ties : ∀ i ∈ L, 0 < w i → A.z i+B.z i+C.z i+D.z i ≤ 1 + 3*(if i = u then 1 else 0)

theorem Ordered.concentrate (h : Ordered L A B C D w u) (full : Full L w ε)
    (dom : ∀ i ∈ L, w i ^ 2 ≤ A.p i * B.p i * C.p i * D.p i) :
    1 - w u ≤ 160*ε := by
  have ab := h.ab.complement h.cd (w:=w) (fun i hi => (dom i hi).trans_eq (by unfold mul;ring))
  have ac := h.ac.complement h.bd (w:=w) (fun i hi => (dom i hi).trans_eq (by unfold mul;ring))
  have bc := h.bc.complement h.ad (w:=w) (fun i hi => (dom i hi).trans_eq (by unfold mul;ring))
  have ep := full.pos
  have es := full.small
  have top := ab.upper
  have unit := (Finset.single_le_sum full.nonneg h.test).trans top
  obtain ⟨a,x₁,x₂⟩ := h.ab.compare ab full
  obtain ⟨_,x₃,x₄⟩ := h.cd.compare ab.flip full
  have b := (h.ac.compare ac full).1
  have c := (h.bc.compare bc full).1
  have lo := ab.atom full h.test
  have hi := ab.flip.atom full h.test
  rw [mul,h.atA,h.atB] at lo
  rw [mul,h.atC,h.atD] at hi
  have main := @Median101.lock (w u) A.on B.on C.on D.on A.side B.side C.side (2*ε)
    (by linarith only [ep]) (by linarith only [es]) (add_nonneg A.prob B.prob)
    (add_nonneg C.prob D.prob) unit h.balancedA h.balancedB C.unit
  suffices t : 1 - w u ≤ 80*(2*ε) by linarith only [t]
  refine main ?_ (by linarith only [lo,ep]) (by linarith only [hi,ep]) ?_
  · have z : (∑ i ∈ L, (w i - if i = u then w i else 0)) ≤
        ∑ i ∈ L, (w i * (A.s i*C.s i) + w i * (B.s i*C.s i) - w i * (A.s i*B.s i)) := by
      refine Finset.sum_le_sum ?_
      intro i r
      rcases (full.nonneg i r).eq_or_lt with e|p
      · simp [← e]
      have k := mul_le_mul_of_nonneg_left (h.side i r p) p.le
      split_ifs at k ⊢ <;> linarith only [k]
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq' _ u,if_pos h.test,
      Finset.sum_sub_distrib,Finset.sum_add_distrib] at z
    have near : 1-ε ≤ ∑ i ∈ L, w i := by
      nlinarith only [full.rich,ep,es,mul_nonneg ep.le (sub_nonneg.mpr es)]
    linarith only [z,near,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp c).1,ep]
  · have z : (∑ i ∈ L, (w i*A.z i+w i*B.z i+w i*C.z i+w i*D.z i)) ≤
        ∑ i ∈ L, (w i + 3*(if i = u then w i else 0)) := by
      refine Finset.sum_le_sum ?_
      intro i r
      rcases (full.nonneg i r).eq_or_lt with e|p
      · simp [← e]
      have k := mul_le_mul_of_nonneg_left (h.ties i r p) p.le
      split_ifs at k ⊢ <;> linarith only [k]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',h.test,↓reduceIte] at z
    linarith only [z,top,x₁,x₂,x₃,x₄,ep]

end
end Split101
#print axioms Split101.Ordered.concentrate


/- Normalized line counts including repeated locations. -/
namespace Split101
open Classical Coincide101
noncomputable section
set_option maxHeartbeats 2600000
variable {V : Type} {S T : Finset V} {x y : V → ℝ}
abbrev Line := ℝ × ℝ

def avg (S : Finset V) (f : V → ℝ) := (∑ i ∈ S, f i) / S.card

theorem avg_const (p : S.Nonempty) (r : ℝ) : avg S (fun _ => r) = r := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr p).ne'
  simp [avg,mul_div_cancel_left₀ r h]

theorem avg_le_one (f : V → ℝ) (h : ∀ i ∈ S, |f i| ≤ 1) : |avg S f| ≤ 1 := by
  rcases S.eq_empty_or_nonempty with e|a
  · simp [avg,e]
  have n : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr a
  rw [avg,abs_div,abs_of_pos n,div_le_iff₀ n,one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum h).trans (by simp))

theorem avg_half {f : V → ℝ} (p : S.Nonempty) (h : Halves S f) :
    |avg S (fun i => sgn (f i))| ≤ 1/2 := by
  have n : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr p
  rw [avg,abs_div,abs_of_pos n,div_le_iff₀ n]
  exact (signs h).trans_eq (by ring)

theorem avg_linear (p : S.Nonempty) (f : V → ℝ) (a b c : ℝ)
    (t : ∀ i ∈ S, c ≤ a*f i+b) : c ≤ a*avg S f+b := by
  rw [← avg_const p c]
  have eqn : a*avg S f+b = avg S (fun i => a*f i+b) := by
    rw [show a*avg S f+b = a*avg S f+avg S (fun _ => b) by rw [avg_const p]]
    simp only [avg,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  rw [eqn]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum t) (Nat.cast_nonneg _)

def hit (x y : V → ℝ) (l : Line) (i : V) := y i = l.1*x i + l.2
def col (S : Finset V) (x y : V → ℝ) (l : Line) := S.filter (hit x y l)
def dist (S : Finset V) (x y : V → ℝ) (l : Line) := ((col S x y l).card:ℝ) / S.card

def sideOf (x y : V → ℝ) (u : Line) (i : V) := sgn (res x y u.1 u.2 i)
def tie (x y : V → ℝ) (u : Line) (i : V) : ℝ := if hit x y u i then 1 else 0

theorem tie_bound (x y : V → ℝ) (u : Line) (i : V) : |tie x y u i| ≤ 1 := by
  unfold tie
  split <;> norm_num

theorem tie_avg (S : Finset V) (x y : V → ℝ) (u : Line) :
    avg S (tie x y u) = dist S x y u := by
  simp [avg,dist,col,tie]

def profile (S : Finset V) (x y : V → ℝ) (u : Line) : Profile Line where
  p := dist S x y
  s l := avg (col S x y l) (sideOf x y u)
  z l := avg (col S x y l) (tie x y u)
  side := avg S (sideOf x y u)
  on := dist S x y u
  base := by intro l; unfold dist; positivity
  bound := fun _ => avg_le_one _ (fun _ _ => sign_bound _)
  zb := fun _ => avg_le_one _ (fun i _ => tie_bound x y u i)
  unit := avg_le_one _ (fun _ _ => sign_bound _)
  prob := by unfold dist; positivity

theorem denormalize (S : Finset V) (x y f : V → ℝ) (l : Line) :
    dist S x y l * avg (col S x y l) f = (∑ i ∈ col S x y l, f i) / S.card := by
  rcases (col S x y l).eq_empty_or_nonempty with e|a
  · simp [avg,dist,e]
  have h : ((col S x y l).card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr a).ne'
  rw [avg,dist,mul_comm,div_mul_div_comm,mul_comm _ (S.card:ℝ)]
  exact mul_div_mul_right _ _ h

def join (x y : V → ℝ) (i j : V) : Line :=
  let m := (y i - y j)/(x i - x j)
  (m, y i - m*x i)

theorem hits {i j : V} (sep : x i ≠ x j) (y : V → ℝ) :
    hit x y (join x y i j) i ∧ hit x y (join x y i j) j := by
  have d := div_mul_cancel₀ (y i - y j) (sub_ne_zero.mpr sep)
  simp only [hit,join]
  constructor <;> linarith only [d]

theorem unique {i j : V} (sep : x i ≠ x j) {l : Line}
    (hi : hit x y l i) (hj : hit x y l j) : l = join x y i j := by
  have h : (y i-y j)/(x i-x j) = l.1 := by
    rw [div_eq_iff (sub_ne_zero.mpr sep)]
    unfold hit at hi hj
    linarith only [hi,hj]
  simp only [join,h]
  exact Prod.ext rfl (by dsimp;unfold hit at hi;linarith)

def Covers (L : Finset Line) (S T : Finset V) (x y : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ T, x i ≠ x j ∧ join x y i j ∈ L

variable {L : Finset Line}

theorem sum_pair (h : Covers L S T x y) (f g : V → ℝ) :
    ∑ l ∈ L, (∑ i ∈ col S x y l, f i) * (∑ j ∈ col T x y l, g j) =
      (∑ i ∈ S, f i) * (∑ j ∈ T, g j) := by
  simp only [col,Finset.sum_filter,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨ne,p⟩ := h i hi j hj
  obtain ⟨a,b⟩ := hits ne y
  rw [Finset.sum_eq_single_of_mem (join x y i j) p]
  · simp only [if_pos a,if_pos b]
  · intro l _ off
    by_cases z : hit x y l i
    · have d : ¬ hit x y l j := fun h => off (unique ne z h)
      simp [d]
    · simp [z]

theorem mean_pair (h : Covers L S T x y) (f g : V → ℝ) :
    ∑ l ∈ L, dist S x y l * dist T x y l *
      (avg (col S x y l) f * avg (col T x y l) g) = avg S f * avg T g := by
  simp_rw [mul_mul_mul_comm (dist S x y _) (dist T x y _) (avg _ f) (avg _ g),denormalize,
    div_mul_div_comm]
  rw [← Finset.sum_div,sum_pair h f g,avg,avg,div_mul_div_comm]

theorem law (h : Covers L S T x y) (s : S.Nonempty) (t : T.Nonempty) (u : Line) :
    Pair L (profile S x y u) (profile T x y u) := by
  have left (f : V → ℝ) :
      ∑ l ∈ L, dist S x y l * dist T x y l * avg (col S x y l) f = avg S f := by
    have b := mean_pair h f (fun _ => 1)
    rw [avg_const t,mul_one] at b
    refine Eq.trans (Finset.sum_congr rfl ?_) b
    intro l _
    rcases (col T x y l).eq_empty_or_nonempty with k|k
    · simp [dist,k]
    · rw [avg_const k,mul_one]
  have right (g : V → ℝ) :
      ∑ l ∈ L, dist S x y l * dist T x y l * avg (col T x y l) g = avg T g := by
    have b := mean_pair h (fun _ => 1) g
    rw [avg_const s,one_mul] at b
    refine Eq.trans (Finset.sum_congr rfl ?_) b
    intro l _
    rcases (col S x y l).eq_empty_or_nonempty with k|k
    · simp [dist,k]
    · rw [avg_const k,one_mul]
  refine ⟨?_,mean_pair h _ _,(left _).trans (tie_avg _ _ _ _),(right _).trans (tie_avg _ _ _ _)⟩
  have b := left (fun _ => 1)
  rw [avg_const s] at b
  refine Eq.trans (Finset.sum_congr rfl ?_) b
  intro l _
  change dist S x y l * dist T x y l = _
  rcases (col S x y l).eq_empty_or_nonempty with k|k
  · simp [dist,k]
  · rw [avg_const k,mul_one]

end
end Split101
#print axioms Split101.law


/- Applying the signed test to actual collinear tuples. -/
namespace Split101
open Classical Coincide101
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} {A B C D : Finset V} {x y : V → ℝ}
  {l u : Line} {i j k : V}

theorem weighted_res (p : hit x y l i) (q : hit x y l j) (r : hit x y l k)
    (u : Line) :
    (x j-x i)*res x y u.1 u.2 k =
      (x j-x k)*res x y u.1 u.2 i + (x k-x i)*res x y u.1 u.2 j := by
  unfold hit at p q r
  unfold res
  rw [p,q,r]
  ring

private theorem inside {a b i j k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : (a+b)*k = a*i+b*j) (hi : 0 ≤ i) (hj : 0 ≤ j) (pos : 0 < i ∨ 0 < j) : 0 < k := by
  apply pos_of_mul_pos_right _ (add_pos ha hb).le
  rw [e]
  exact pos.elim (fun z => add_pos_of_pos_of_nonneg (mul_pos ha z) (mul_nonneg hb.le hj))
    (fun z => add_pos_of_nonneg_of_pos (mul_nonneg ha.le hi) (mul_pos hb z))

theorem point_sign (p : hit x y l i) (q : hit x y l j) (r : hit x y l k)
    (h : x i < x k) (g : x k < x j) (u : Line) :
    1 - (if l = u then (1:ℝ) else 0) ≤
      sideOf x y u i*sideOf x y u k + sideOf x y u j*sideOf x y u k -
        sideOf x y u i*sideOf x y u j := by
  have z := weighted_res p q r u
  rw [show x j-x i = x j-x k+(x k-x i) by ring] at z
  have mk := inside (sub_pos.mpr g) (sub_pos.mpr h) z
  have n : (x j-x k+(x k-x i)) * -res x y u.1 u.2 k =
      (x j-x k) * -res x y u.1 u.2 i + (x k-x i) * -res x y u.1 u.2 j := by
    linarith only [z]
  have neg := inside (sub_pos.mpr g) (sub_pos.mpr h) n
  unfold sideOf
  rw [Median101.ordered _ _ _ mk (fun a b c => neg_pos.mp
    (neg (neg_nonneg.mpr a) (neg_nonneg.mpr b) (c.imp neg_pos.mpr neg_pos.mpr)))]
  split_ifs with t d e
  · norm_num
  · norm_num
  · have ne := (h.trans g).ne
    exact (t ((unique ne p q).trans (unique ne (sub_eq_zero.mp e.1) (sub_eq_zero.mp e.2)).symm)).elim
  · norm_num

private theorem average3 (a : A.Nonempty) (b : B.Nonempty) (c : C.Nonempty)
    (f : V → ℝ) (d : ℝ)
    (p : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, d ≤ f i*f k+f j*f k-f i*f j) :
    d ≤ avg A f*avg C f+avg B f*avg C f-avg A f*avg B f := by
  have h (i) (hi : i ∈ A) (j) (hj : j ∈ B) :
      d ≤ f i*avg C f+f j*avg C f-f i*f j := by
    have z := avg_linear c f (f i+f j) (-(f i*f j)) d
      (fun k hk => by linarith only [p i hi j hj k hk])
    linarith only [z]
  have g (i) (hi : i ∈ A) :
      d ≤ f i*avg C f+avg B f*avg C f-f i*avg B f := by
    have z := avg_linear b f (avg C f-f i) (f i*avg C f) d
      (fun j hj => by linarith only [h i hi j hj])
    linarith only [z]
  have z := avg_linear a f (avg C f - avg B f) (avg B f*avg C f) d
    (fun i hi => by linarith only [g i hi])
  linarith only [z]

def Separated (x : V → ℝ) (A B : Finset V) := ∀ i ∈ A, ∀ j ∈ B, x i < x j

theorem signs_on (a : (col A x y l).Nonempty) (b : (col B x y l).Nonempty)
    (c : (col C x y l).Nonempty) (ac : Separated x A C) (cb : Separated x C B) (u : Line) :
    1 - (if l = u then (1:ℝ) else 0) ≤
      (profile A x y u).s l*(profile C x y u).s l +
      (profile B x y u).s l*(profile C x y u).s l -
      (profile A x y u).s l*(profile B x y u).s l := by
  refine average3 a b c (sideOf x y u) _ ?_
  intro i hi j hj k hk
  obtain ⟨ai,p⟩ := Finset.mem_filter.mp hi
  obtain ⟨bj,q⟩ := Finset.mem_filter.mp hj
  obtain ⟨ck,r⟩ := Finset.mem_filter.mp hk
  exact point_sign p q r (ac i ai k ck) (cb k ck j bj) u

private theorem tie_witness (t : (profile A x y u).z l ≠ 0) :
    ∃ i ∈ A, hit x y l i ∧ hit x y u i := by
  by_contra! e
  apply t
  change avg (col A x y l) (tie x y u) = 0
  unfold avg
  rw [Finset.sum_eq_zero,zero_div]
  intro i hi
  obtain ⟨m,p⟩ := Finset.mem_filter.mp hi
  exact if_neg (e i m p)

theorem disjoint_ties (sep : Separated x A B) (different : l ≠ u)
    (t : (profile A x y u).z l ≠ 0) : (profile B x y u).z l = 0 := by
  by_contra h
  obtain ⟨i,a,p,q⟩ := tie_witness t
  obtain ⟨j,b,r,s⟩ := tie_witness h
  have ne := (sep i a j b).ne
  exact different ((unique ne p r).trans (unique ne q s).symm)

theorem ties_on (ab : Separated x A B) (ac : Separated x A C) (ad : Separated x A D)
    (bc : Separated x B C) (bd : Separated x B D) (cd : Separated x C D)
    (y : V → ℝ) (u l : Line) :
    (profile A x y u).z l + (profile D x y u).z l +
      (profile B x y u).z l + (profile C x y u).z l ≤
      1 + 3*(if l = u then 1 else 0) := by
  have a := (abs_le.mp ((profile A x y u).zb l)).2
  have b := (abs_le.mp ((profile B x y u).zb l)).2
  have c := (abs_le.mp ((profile C x y u).zb l)).2
  have d := (abs_le.mp ((profile D x y u).zb l)).2
  split
  · linarith
  next ne =>
    by_cases h : (profile A x y u).z l = 0
    · by_cases g : (profile B x y u).z l = 0
      · by_cases k : (profile C x y u).z l = 0
        · linarith
        · linarith only [h,g,c,disjoint_ties cd ne k]
      · linarith only [h,b,disjoint_ties bc ne g,disjoint_ties bd ne g]
    · linarith only [a,disjoint_ties ab ne h,disjoint_ties ac ne h,disjoint_ties ad ne h]

end
end Split101
#print axioms Split101.signs_on
#print axioms Split101.ties_on


/- Four separated columns force one heavy line if complementary pair bounds nearly saturate. -/
namespace Split101
open Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {V : Type} {A B C D : Finset V} {x y : V → ℝ}
  {L : Finset Line} {w : Line → ℝ} {ε : ℝ}

theorem Separated.thenSep (ab : Separated x A B) (bc : Separated x B C)
    (b : B.Nonempty) : Separated x A C := by
  obtain ⟨j,hj⟩ := b
  exact fun i hi k hk => (ab _ hi _ hj).trans (bc _ hj _ hk)

theorem col_nz {l : Line} (h : dist A x y l ≠ 0) : (col A x y l).Nonempty := by
  by_contra! empty
  exact h (by simp [dist,empty])

def complete (L : Finset Line) (S : Finset V) (x y : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, x i ≠ x j → join x y i j ∈ L

theorem bisection_line (s : A.Nonempty) (t : B.Nonempty)
    (apart : Separated x A B) (y : V → ℝ) (cov : Covers L A B x y) :
    ∃ u ∈ L, Halves A (res x y u.1 u.2) ∧ Halves B (res x y u.1 u.2) := by
  obtain ⟨m,b,⟨i,hi,r⟩,⟨j,hj,z⟩,p,q⟩ := bisect (y:=y) s t apart
  have e : (m,b) = join x y i j := unique (apart i hi j hj).ne r z
  exact ⟨(m,b),e.symm ▸ (cov i hi j hj).2,p,q⟩

theorem concentration
    (a : A.Nonempty) (b : B.Nonempty) (c : C.Nonempty) (d : D.Nonempty)
    (ab : Separated x A B) (bc : Separated x B C) (cd : Separated x C D)
    (cov : complete L (A ∪ B ∪ C ∪ D) x y)
    (h : Full L w ε)
    (dom : ∀ l ∈ L, w l ^ 2 ≤ dist A x y l * dist B x y l * dist C x y l * dist D x y l) :
    ∃ u ∈ L, 1-w u ≤ 160*ε := by
  have ac := ab.thenSep bc b
  have ad := ac.thenSep cd c
  have bd := bc.thenSep cd c
  let S := A ∪ B ∪ C ∪ D
  have sa : A ⊆ S := by intro i hi;simp [S,hi]
  have sb : B ⊆ S := by intro i hi;simp [S,hi]
  have sc : C ⊆ S := by intro i hi;simp [S,hi]
  have sd : D ⊆ S := by intro i hi;simp [S,hi]
  have f {T U : Finset V} (ts : T ⊆ S) (us : U ⊆ S) (sep : Separated x T U) :
      Covers L T U x y := fun _ i _ j =>
    ⟨(sep _ i _ j).ne,cov _ (ts i) _ (us j) (sep _ i _ j).ne⟩
  have g {T U : Finset V} (ts : T ⊆ S) (us : U ⊆ S) (sep : Separated x U T) :
      Covers L T U x y := fun _ i _ j =>
    ⟨(sep _ j _ i).ne',cov _ (ts i) _ (us j) (sep _ j _ i).ne'⟩
  obtain ⟨u,hu,pa,pd⟩ := bisection_line a d ad y (f sa sd ad)
  have P : Ordered L (profile A x y u) (profile D x y u)
      (profile B x y u) (profile C x y u) w u := by
    refine ⟨law (f sa sd ad) a d u, law (f sb sc bc) b c u,
      law (f sa sb ab) a b u, law (g sd sc cd) d c u, law (g sd sb bd) d b u,
      law (f sa sc ac) a c u,hu,rfl,rfl,rfl,rfl,avg_half a pa,avg_half d pd,?_,?_⟩
    · intro l hl pos
      have v := (sq_pos_of_pos pos).trans_le (dom l hl)
      have nz : dist A x y l ≠ 0 ∧ dist B x y l ≠ 0 ∧ dist D x y l ≠ 0 := by
        have z := v.ne'
        simp only [ne_eq,mul_eq_zero,not_or] at z
        exact ⟨z.1.1.1,z.1.1.2,z.2⟩
      have t := signs_on (col_nz nz.1) (col_nz nz.2.2) (col_nz nz.2.1) ab bd u
      by_cases e : l = u <;> simpa only [e,↓reduceIte] using t
    · intro l _ _
      have t := ties_on ab ac ad bc bd cd y u l
      by_cases e : l = u <;> simpa only [e,↓reduceIte] using t
  refine ⟨u,hu,P.concentrate h (fun l hl => ?_)⟩
  apply (dom l hl).trans_eq
  change _ = dist A x y l * dist D x y l * dist B x y l * dist C x y l
  ring

end
end Split101
#print axioms Split101.concentration

