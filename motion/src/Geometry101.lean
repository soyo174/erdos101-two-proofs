import EntryGeoTail101
/- Geometry101 -/
section
noncomputable section
namespace Geometric101
open Classical CapVal101 CapChart101 CapDiagonal101
open CapAD101 (Quad)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1200000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ} {q : Quad V → Four V} {role : V → Role}
structure Picture (S : List V) (E : List (Quad V)) (Y : V → XYZ → ℝ)
    (q : Quad V → Four V) (role : V → Role) : Prop where
  real : FrameGraph S E Y
  thin : ThinLines S Y
  ord : ∀ e ∈ E, Reorder (convert e) (q e)
  algn : ∀ e ∈ E, (q e).Aligned role
def defect (t : V → ℝ) (p : Four V) := t p.a + t p.b - t p.c
theorem popular {α β : Type} [DecidableEq β] (L : List α) (nd : L.Nodup)
    (U : Finset β) (hu : U.Nonempty) (f : α → β) (hf : ∀ i ∈ L, f i ∈ U) :
    ∃ d ∈ U, L.length ≤ U.card * (L.filter fun i => decide (f i = d)).length := by
  let slice := fun d => L.filter fun i => decide (f i = d)
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image U (fun d => (slice d).length) hu
  refine ⟨d,hd,?_⟩
  have incl : L.toFinset ⊆ U.biUnion (fun d => (slice d).toFinset) := by
    intro i hi
    have h := List.mem_toFinset.mp hi
    exact Finset.mem_biUnion.mpr ⟨f i,hf i h,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩)⟩
  rw [← List.toFinset_card_of_nodup nd]
  refine ((Finset.card_le_card incl).trans Finset.card_biUnion_le).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ (slice d).length ?_) (by simp [slice])
  intro r hr
  have h : (slice r).Nodup := nd.filter _
  rw [List.toFinset_card_of_nodup h]
  exact hm r hr
theorem unit_floor {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| < 1 := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  rw [h] at hx hx'
  exact abs_lt.mpr (by constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y])
def carry (t : V → ℝ) (p : Four V) : ℤ := ⌊t p.a⌋ + ⌊t p.b⌋ - ⌊t p.c⌋
theorem carry_bound {K : ℕ} {t : V → ℝ} {p : Four V}
    (h : |defect t p| ≤ K) : carry t p ∈ Finset.Icc (-(K:ℤ)-2) ((K:ℤ)+2) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  unfold defect at lo hi
  have a := Int.floor_le (t p.a)
  have b := Int.floor_le (t p.b)
  have c := Int.floor_le (t p.c)
  have a' := Int.lt_floor_add_one (t p.a)
  have b' := Int.lt_floor_add_one (t p.b)
  have c' := Int.lt_floor_add_one (t p.c)
  have h' : -(K:ℝ)-2 ≤ (carry t p : ℝ) ∧ (carry t p : ℝ) ≤ (K:ℝ)+2 := by
    unfold carry
    push_cast
    constructor <;> linarith
  apply Finset.mem_Icc.mpr
  exact_mod_cast h'
end Geometric101
end
namespace Geometric101
open Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {V L : Type} {S : Finset V} {E : Finset L} {v : V → ℤ}
def bin (S : Finset V) (v : V → ℤ) (z : ℤ) := S.filter fun i => v i = z
def indexIn (B : Finset V) (i : V) : ℕ :=
  if h : i ∈ B then (B.equivFin ⟨i,h⟩).val else 0
def serial (S : Finset V) (v : V → ℤ) (i : V) : ℕ := indexIn (bin S v (v i)) i
theorem serial_inj {i j : V} (hi : i ∈ S) (hj : j ∈ S)
    (hv : v i = v j) (hs : serial S v i = serial S v j) : i = j := by
  have h : i ∈ bin S v (v j) := Finset.mem_filter.mpr ⟨hi,hv⟩
  have h' : j ∈ bin S v (v j) := Finset.mem_filter.mpr ⟨hj,rfl⟩
  unfold serial at hs
  rw [hv] at hs
  simp only [indexIn,dif_pos h,dif_pos h'] at hs
  exact congrArg Subtype.val ((bin S v (v j)).equivFin.injective (Fin.ext hs))
/-- Every marked line is charged once for each point sharing the first
coordinate. The charged pair determines the line. -/
theorem cost (a b : L → V) (ha : ∀ e ∈ E, a e ∈ S) (hb : ∀ e ∈ E, b e ∈ S)
    (uniq : ∀ e ∈ E, ∀ f ∈ E, b e = b f → v (a e) = v (a f) → e = f) :
    ∑ e ∈ E, serial S v (a e) ≤ S.card ^ 2 := by
  have step : ∑ e ∈ E, serial S v (a e) ≤ ∑ e ∈ E, (bin S v (v (a e))).card := by
    refine Finset.sum_le_sum ?_
    intro e he
    have h : a e ∈ bin S v (v (a e)) := Finset.mem_filter.mpr ⟨ha e he,rfl⟩
    simp only [serial,indexIn,dif_pos h]
    exact (Fin.isLt _).le
  refine step.trans ?_
  rw [← Finset.card_sigma, pow_two, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun z => (z.2,b z.1)) ?_ ?_
  · intro z hz
    obtain ⟨he,hi⟩ := Finset.mem_sigma.mp hz
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).1,hb _ he⟩
  · rintro ⟨e,i⟩ he ⟨f,j⟩ hf h
    obtain ⟨hei,hi⟩ := Finset.mem_sigma.mp he
    obtain ⟨hfj,hj⟩ := Finset.mem_sigma.mp hf
    change (i,b e) = (j,b f) at h
    obtain ⟨rfl,hb'⟩ := Prod.mk.inj h
    have ev := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    rw [uniq e hei f hfj hb' ev]
theorem pay {J n : ℕ} (c : L → ℕ) (h : ∑ e ∈ E, c e ≤ 2 * n^2)
    (large : n^2 ≤ J * E.card) : n^2 ≤ 2 * J * (E.filter fun e => c e ≤ 4*J).card := by
  let small := E.filter fun e => c e ≤ 4*J
  let big := E.filter fun e => ¬ c e ≤ 4*J
  have split : small.card + big.card = E.card := Finset.card_filter_add_card_filter_not ..
  have h' : 4*J*big.card ≤ 2*n^2 := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum ?_).trans ((Finset.sum_le_sum_of_subset
      (Finset.filter_subset (fun e => ¬ c e ≤ 4*J) E)).trans h)
    intro x hx
    exact le_of_not_ge (Finset.mem_filter.mp hx).2
  rw [← split,mul_add] at large
  change n^2 ≤ 2 * J * small.card
  rw [mul_assoc] at h' ⊢
  omega
end
end Geometric101
noncomputable section
namespace Geometric101
open Classical CapVal101 CapChart101 CapDiagonal101
open CapAD101 (Quad)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ} {q : Quad V → Four V} {role : V → Role}
theorem Picture.sub (P : Picture S E Y q role) {F : List (Quad V)} (sub : F.Sublist E) :
    Picture S F Y q role :=
  ⟨P.real.restrict (List.Sublist.refl _) sub
    (fun e he => P.real.g.vertices e (sub.subset he)), P.thin,
    fun e he => P.ord e (sub.subset he), fun e he => P.algn e (sub.subset he)⟩
def InjectC {α : Type} (S : List V) (role : V → Role) (v : V → α) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, role i = .C → role j = .C → v i = v j → i = j
def tags (S : List V) (v : V → ℤ) (p : Four V) :=
  serial S.toFinset v p.a + serial S.toFinset v p.b
def pairCode (S : List V) (role : V → Role) (v : V → ℤ) (k : ℕ) (i : V) : ℂ × ℂ :=
  (v i, ((if role i = .C then k else serial S.toFinset v i : ℕ) : ℂ))
theorem tagged {v : V → ℤ} {k : ℕ} (P : Picture S E Y q role) (inj : InjectC S role v)
    (eq : ∀ e ∈ E, v (q e).a + v (q e).b = v (q e).c)
    (hk : ∀ e ∈ E, tags S v (q e) = k) :
    Additive S E q role (pairCode S role v k) := by
  constructor
  · intro i hi j hj _ same h
    simp only [pairCode,Prod.mk.injEq,Int.cast_inj,Nat.cast_inj,same] at h
    by_cases hc : role j = .C
    · exact inj i hi j hj (same.trans hc) hc h.1
    · exact serial_inj (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
        h.1 (by simpa [hc] using h.2)
  · intro e he
    obtain ⟨A,B,C,_⟩ := P.algn e he
    apply Prod.ext
    · simp only [Prod.fst_add,pairCode]
      exact_mod_cast eq e he
    · simp [pairCode,A,B,C]
      exact_mod_cast hk e he
theorem budget {v : V → ℤ} (P : Picture S E Y q role) (fam : CapBall101.Family S E q)
    (inj : InjectC S role v) (eq : ∀ e ∈ E, v (q e).a + v (q e).b = v (q e).c) :
    ∑ e ∈ E.toFinset, tags S v (q e) ≤ 2 * S.length^2 := by
  have ha : ∀ e ∈ E.toFinset, (q e).a ∈ S.toFinset := fun e he =>
    List.mem_toFinset.mpr (fam.member e (List.mem_toFinset.mp he)).1
  have hb : ∀ e ∈ E.toFinset, (q e).b ∈ S.toFinset := fun e he =>
    List.mem_toFinset.mpr (fam.member e (List.mem_toFinset.mp he)).2.1
  have ce (e) (he : e ∈ E) (f) (hf : f ∈ E)
      (xa : v (q e).a = v (q f).a) (xb : v (q e).b = v (q f).b) : (q e).c = (q f).c := by
    apply inj _ (fam.member e he).2.2.1 _ (fam.member f hf).2.2.1
      (P.algn e he).2.2.1 (P.algn f hf).2.2.1
    rw [← eq e he, ← eq f hf, xa, xb]
  unfold tags
  rw [Finset.sum_add_distrib,two_mul,← List.toFinset_card_of_nodup P.real.nv]
  apply Nat.add_le_add
  · apply cost _ _ ha hb
    intro e he f hf eb ea
    replace he := List.mem_toFinset.mp he
    replace hf := List.mem_toFinset.mp hf
    exact fam.unique e he f hf _ _ (fam.distinct e he).2.2.2.1
      (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) (.inr (.inl eb))
      (.inr (.inr (.inl (ce e he f hf ea (congrArg v eb)))))
  · apply cost _ _ hb ha
    intro e he f hf ea eb
    replace he := List.mem_toFinset.mp he
    replace hf := List.mem_toFinset.mp hf
    exact fam.unique e he f hf _ _ (fam.distinct e he).2.1
      (.inl rfl) (.inr (.inr (.inl rfl))) (.inl ea)
      (.inr (.inr (.inl (ce e he f hf (congrArg v ea) eb))))
theorem one_integer (V : Type) (J : ℕ) :
    ∃ N : ℕ, ∀ {S : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ}
      {q : Quad V → Four V} {role : V → Role} {v : V → ℤ},
      N ≤ S.length → Picture S E Y q role → InjectC S role v →
      (∀ e ∈ E, v (q e).a + v (q e).b = v (q e).c) → J * E.length < S.length^2 := by
  let D := J * 256
  let U := Finset.range (4*D+1)
  obtain ⟨N,run⟩ := CapNoAdd101.noDense V (2 * D * U.card)
  refine ⟨N,?_⟩
  intro S E Y q role v hn P inj eq
  by_contra! dense
  obtain ⟨F,sub,hF,fam⟩ := CapBall101.directed_family P.real.nd P.real.g.properE
    P.real.g.vertices P.real.uq
  have H := P.sub sub
  have fam' : CapBall101.Family S F q := fam.relabel (fun e he => (H.ord e he).1)
    (fun e he => (H.ord e he).2)
  have large : S.length^2 ≤ D * F.toFinset.card := by
    rw [List.toFinset_card_of_nodup H.real.nd,show D = J*256 from rfl,mul_assoc]
    exact dense.trans (Nat.mul_le_mul_left J hF)
  have paid := pay (fun e => tags S v (q e))
    (budget H fam' inj (fun e he => eq e (sub.subset he))) large
  let G := F.filter fun e => decide (tags S v (q e) ≤ 4*D)
  have sg : G.Sublist F := List.filter_sublist
  have hg : G.toFinset = F.toFinset.filter fun e => tags S v (q e) ≤ 4*D := by
    ext; simp [G]
  rw [← hg,List.toFinset_card_of_nodup (H.sub sg).real.nd] at paid
  have hu : U.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k,_,many⟩ := popular G (H.sub sg).real.nd U hu (fun e => tags S v (q e))
    (fun _ he => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (of_decide_eq_true (List.mem_filter.mp he).2)))
  let T := G.filter fun e => decide (tags S v (q e) = k)
  have st : T.Sublist G := List.filter_sublist
  have st' := (st.trans sg).trans sub
  have Z := P.sub st'
  have h := run hn Z.real Z.thin Z.ord Z.algn (tagged Z inj
    (fun e he => eq e (st'.subset he)) (fun _ he => of_decide_eq_true (List.mem_filter.mp he).2))
  rw [mul_assoc (2*D)] at h
  exact h.not_ge (paid.trans (Nat.mul_le_mul_left (2*D) many))
end Geometric101
end
noncomputable section
namespace Geometric101
open Classical CapVal101 CapChart101 CapDiagonal101
open CapAD101 (Quad)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type}
def GapC (S : List V) (role : V → Role) (t : V → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, role i = .C → role j = .C → i ≠ j → 1 ≤ |t i - t j|
theorem one_real (V : Type) (J K : ℕ) :
    ∃ N : ℕ, ∀ {S : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ}
      {q : Quad V → Four V} {role : V → Role} {t : V → ℝ},
      N ≤ S.length → Picture S E Y q role → GapC S role t →
      (∀ e ∈ E, |defect t (q e)| ≤ K) → J * E.length < S.length^2 := by
  let U := Finset.Icc (-(K:ℤ)-2) ((K:ℤ)+2)
  obtain ⟨N,run⟩ := one_integer V (J * U.card)
  refine ⟨N,?_⟩
  intro S E Y q role t hs P sep herr
  have hu : U.Nonempty := ⟨0,Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨d,_,many⟩ := popular E P.real.nd U hu (fun e => carry t (q e))
    (fun e he => carry_bound (herr e he))
  let F := E.filter fun e => decide (carry t (q e) = d)
  have sub : F.Sublist E := List.filter_sublist
  let v := fun i => ⌊t i⌋ + if role i = .C then d else 0
  have inj : InjectC S role v := by
    intro i hi j hj a b eq
    by_contra ne
    simp only [v,a,b,if_true,add_left_inj] at eq
    exact (unit_floor eq).not_ge (sep i hi j hj a b ne)
  have h := run hs (P.sub sub) inj (by
    intro e he
    have z : carry t (q e) = d := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨A,B,C,_⟩ := P.algn e (sub.subset he)
    simp [v,A,B,C]
    exact (sub_eq_iff_eq_add.mp z).trans (add_comm _ _))
  rw [mul_assoc] at h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left J many) h
/-- The projection needs to separate only points used as outputs.
There is no condition on the other two functions, including their multiplicities. -/
def Spaced (E : List (Quad V)) (q : Quad V → Four V) (x : V → ℝ) (δ : ℝ) :=
  ∀ e ∈ E, ∀ f ∈ E, (q e).c ≠ (q f).c → δ ≤ |x (q e).c - x (q f).c|
theorem strips (V : Type) (J K : ℕ) :
    ∃ N : ℕ, ∀ {S : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ}
      {q : Quad V → Four V} {a b x : V → ℝ} {δ : ℝ},
      N ≤ S.length → FrameGraph S E Y → ThinLines S Y →
      (∀ e ∈ E, Reorder (convert e) (q e)) →
      0 < δ → Spaced E q x δ →
      (∀ e ∈ E, |a (q e).a + b (q e).b - x (q e).c| ≤ K * δ) →
      J * E.length < S.length^2 := by
  obtain ⟨N,run⟩ := one_real V (J * 256) K
  refine ⟨N,?_⟩
  intro S E Y q a b x δ hn G thin ord pos gap err
  have mem : ∀ e ∈ E, (q e).InList S := by
    intro e he
    have use (i) (hi : (q e).Uses i) : i ∈ S :=
      incident_mem G he ((ord e he).2 i hi)
    exact ⟨use _ (.inl rfl), use _ (.inr (.inl rfl)),
      use _ (.inr (.inr (.inl rfl))), use _ (.inr (.inr (.inr rfl)))⟩
  obtain ⟨r,F,s,h,al⟩ := CapRoles101.coherent_roles S E q mem (fun e he => (ord e he).1)
  let output := fun i => ∃ e ∈ E, (q e).c = i
  let role := fun i => if r i = .C ∧ ¬ output i then Role.D else r i
  have align : ∀ e ∈ F, (q e).Aligned role := by
    intro e he
    obtain ⟨A,B,C,D⟩ := al e he
    have c : output (q e).c := ⟨e,s.subset he,rfl⟩
    unfold CapRoles101.Quad.Aligned Positioned
    simp [role,A,B,C,D,c]
  have used (i) (hi : role i = .C) : output i := by
    unfold role at hi
    split at hi <;> grind
  have P : Picture S F Y q role :=
    ⟨G.restrict (List.Sublist.refl _) s (fun e he => G.g.vertices e (s.subset he)),
     thin,fun e he => ord e (s.subset he),align⟩
  let t := fun i => (if role i = .A then a i else if role i = .B then b i else x i) / δ
  have sep : GapC S role t := by
    intro i _ j _ ci cj ne
    obtain ⟨e,he,rfl⟩ := used i ci
    obtain ⟨f,hf,rfl⟩ := used j cj
    simp [t,ci,cj,← sub_div,abs_div,abs_of_pos pos,le_div_iff₀ pos]
    exact gap e he f hf ne
  have h' := run hn P sep (by
    intro e he
    obtain ⟨A,B,C,_⟩ := align e he
    simp [defect,t,A,B,C,← add_div,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact err e (s.subset he))
  rw [mul_assoc] at h'
  exact lt_of_le_of_lt (Nat.mul_le_mul_left J h) h'
end Geometric101
end
end
section
/- A sign identity for a three-column affine relation, and a quantitative
concentration bound for three pairs of comparison laws. -/
namespace Coincide101
open Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {I : Type}

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

theorem sign_identity (x y : ℝ) :
    sgn x * sgn (x+y) + sgn y * sgn (x+y) + -(sgn x * sgn y) =
      if x = 0 ∧ y = 0 then 0 else 1 := by
  unfold sgn
  split_ifs <;> grind

theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn
  split_ifs <;> grind

theorem sign_bound (x : ℝ) : |sgn x| ≤ 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- Under two independent uniform draws of a pair, the sign product
has mean zero. Swap the first coordinate of the two draws. -/
theorem balanced {A B : Type} (S : Finset A) (T : Finset B) (x : A → ℝ) (y : B → ℝ) :
    ∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T, sgn (x p.1 - x q.1) * sgn (y p.2 - y q.2) = 0 := by
  have sym {U : Type} (F : Finset U) (z : U → ℝ) :
      ∑ a ∈ F, ∑ b ∈ F, sgn (z a - z b) = 0 := by
    have h : ∑ a ∈ F, ∑ b ∈ F, sgn (z a - z b) =
        -(∑ a ∈ F, ∑ b ∈ F, sgn (z a - z b)) := by
      conv => lhs; rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← sgn_neg,neg_sub]
    linarith
  simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,sym T y,mul_zero,Finset.sum_const_zero]

/-- P and Q are the laws of the two complementary pairs of slots. -/
structure Test (F : Finset I) (w h : I → ℝ) : Prop where
  bound : ∀ i ∈ F, |h i| ≤ 1
  witnesses : ∃ P Q : I → ℝ,
    (∀ i ∈ F, 0 ≤ P i ∧ 0 ≤ Q i ∧ (w i)^2 ≤ P i * Q i) ∧
    (∑ i ∈ F, P i) ≤ 1 ∧ (∑ i ∈ F, Q i) ≤ 1 ∧
    ∑ i ∈ F, h i * P i = 0

private theorem quadratic {u p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : u^2 ≤ p*q) : 2*d*u ≤ d^2*p + q := by
  have k : (2*d*u)^2 ≤ (d^2*p+q)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg d),sq_nonneg (d^2*p-q)]
  have m : 0 ≤ d^2*p+q := by positivity
  exact le_of_sq_le_sq k m

theorem compare {F : Finset I} {w h : I → ℝ} (law : Test F w h) (t : ℝ) :
    2 * (∑ i ∈ F, w i) + 2*t*(∑ i ∈ F, h i*w i) ≤ 2 + t^2 := by
  obtain ⟨b,⟨P,Q,g,p,q,eq⟩⟩ := law
  have point (i) (hi : i ∈ F) :
      2*w i + 2*t*(h i*w i) ≤ (1+t^2)*P i + Q i + 2*t*(h i*P i) := by
    obtain ⟨a,c,u⟩ := g i hi
    have d := quadratic (d := 1+t*h i) a c u
    have e : h i ^ 2 ≤ 1 := by
      obtain ⟨l,r⟩ := abs_le.mp (b i hi)
      nlinarith
    have j := mul_le_mul_of_nonneg_right e (mul_nonneg (sq_nonneg t) a)
    linarith only [d,j]
  have m := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,eq,mul_zero,add_zero] at m
  exact m.trans ((add_le_add (mul_le_mul_of_nonneg_left p (by positivity)) q).trans (by linarith))

/-- The mass of pairs with different first or second coordinates is small
as soon as the total normalized mass is close to one. -/
theorem concentration (F : Finset I) (w x y : I → ℝ) (t : ℝ)
    (h₁ : Test F w (fun i => sgn (x i) * sgn (x i+y i)))
    (h₂ : Test F w (fun i => sgn (y i) * sgn (x i+y i)))
    (h₃ : Test F w (fun i => -(sgn (x i) * sgn (y i)))) :
    2*t*(∑ i ∈ F, if x i = 0 ∧ y i = 0 then 0 else w i) ≤
      6*(1-∑ i ∈ F, w i) + 3*t^2 := by
  have eq : (∑ i ∈ F, if x i = 0 ∧ y i = 0 then 0 else w i) =
      (∑ i ∈ F, sgn (x i)*sgn (x i+y i)*w i) +
      (∑ i ∈ F, sgn (y i)*sgn (x i+y i)*w i) +
      (∑ i ∈ F, -(sgn (x i)*sgn (y i))*w i) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul _ _ (w i),← add_mul _ _ (w i),sign_identity]
    split <;> simp
  rw [eq]
  linarith only [compare h₁ t,compare h₂ t,compare h₃ t]

end
end Coincide101
#print axioms Coincide101.balanced
#print axioms Coincide101.concentration
end

section
/- A pointwise side test and a quantitative bound for four ordered slots. -/
namespace Median101
open Coincide101
set_option maxHeartbeats 1300000

/-- A point of a line segment has height strictly between the two end
heights unless they coincide. The signed side identity also allows ties. -/
theorem ordered (x y z : ℝ)
    (pp : 0 ≤ x → 0 ≤ y → 0 < x ∨ 0 < y → 0 < z)
    (nn : x ≤ 0 → y ≤ 0 → x < 0 ∨ y < 0 → z < 0) :
    sgn x * sgn z + sgn y * sgn z - sgn x * sgn y =
      if x = 0 ∧ y = 0 then 0 else 1 := by
  unfold sgn
  split_ifs <;> grind

theorem median_bounds {p a : ℝ} (above : a ≤ p) (below : -a ≤ p)
    (nonzero : |a| ≤ 1 - p) : |a| ≤ 1/2 := by
  have h : |a| ≤ p := abs_le.mpr ⟨by linarith,above⟩
  linarith

theorem test_bound {a b c : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2)
    (hc : |c| ≤ 1) : a*c + b*c - a*b ≤ 3/4 := by
  obtain ⟨l,u⟩ := abs_le.mp ha
  obtain ⟨v,w⟩ := abs_le.mp hb
  obtain ⟨g,k⟩ := abs_le.mp hc
  rcases le_total 0 (a+b) with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr w),
      mul_nonneg h (sub_nonneg.mpr k)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v),
      mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr g)]

/-- h is the probability that all four points lie on the median line.
The four p's are the probabilities for independent draws from each group.
The error parameter bounds each comparison with the independent pair laws. -/
theorem lock {h p q r s a b c ε : ℝ} (ep : 0 ≤ ε) (small : ε ≤ 1/100)
    (pos₁ : 0 ≤ p+q) (pos₂ : 0 ≤ r+s) (prob : h ≤ 1) (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1)
    (side : 1-h ≤ a*c + b*c - a*b + 3*ε)
    (ends : h - ε ≤ p*q) (inner : h - ε ≤ r*s)
    (union : p+q+r+s ≤ 1+3*h+4*ε) : 1-h ≤ 80*ε := by
  have low : 1/5 ≤ h := by linarith [test_bound ha hb hc]
  have x : 4*(h-ε) ≤ (p+q)^2 := by nlinarith [sq_nonneg (p-q)]
  have y : 4*(h-ε) ≤ (r+s)^2 := by nlinarith [sq_nonneg (r-s)]
  have z : 16*(h-ε) ≤ (1+3*h+4*ε)^2 := by
    rcases le_total (p+q) (r+s) with d|d
    · have e : 2*(p+q) ≤ 1+3*h+4*ε := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr e)
        (show 0 ≤ 1+3*h+4*ε+2*(p+q) by linarith)]
    · have e : 2*(r+s) ≤ 1+3*h+4*ε := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr e)
        (show 0 ≤ 1+3*h+4*ε+2*(r+s) by linarith)]
  have d : (1-h)*(9*h-1) ≤ 64*ε := by
    nlinarith [mul_nonneg ep (sub_nonneg.mpr prob),mul_nonneg ep (sub_nonneg.mpr small)]
  nlinarith [mul_nonneg (sub_nonneg.mpr prob) (sub_nonneg.mpr low)]

end Median101
#print axioms Median101.ordered
#print axioms Median101.lock
end
