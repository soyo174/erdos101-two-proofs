import EntryGeoGrid101
/- CapDiagonal101 -/
section
namespace CapDiagonal101
open Classical  CapVal101 CapRecords101 CapSupply101 CapChart101   CapPlane101
open CapAD101 (Quad pop proper)
open CapBall101 (Four Reorder)
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type} {S:List V} {E:List (Quad V)} {Y:V→XYZ→ℝ}  {a b c:V} {e:Quad V} {r:ℂ}
/-- The three active affine colors have injective additive labels.
The fourth role is only used for the real four-point incidences. -/
def Additive (S:List V) (E:List (Quad V)) (q:Quad V→Four V) (role:V→Role)
    (label:V→ℂ × ℂ) :=
  (∀ i∈S,∀j∈S,role i≠.D → role i=role j → label i=label j → i=j) ∧
   ∀e∈E, label (q e).a + label (q e).b = label (q e).c
def NoDenseAdd (V:Type) :=
  ∀J:ℕ,∃N:ℕ,∀{S:List V} {E:List (Quad V)} {Y:V→XYZ→ℝ}
     {q:Quad V→Four V} {role:V→Role} {label:V→ℂ × ℂ},
    N≤S.length → FrameGraph S E Y → ThinLines S Y →
    (∀e∈E,Reorder (CapBall101.convert e) (q e)) →
    (∀e∈E,(q e).Aligned role) → Additive S E q role label → J*E.length < S.length^2
end
end CapDiagonal101
end

/- CapChar101 -/
section
noncomputable section
namespace CapChar101
open Classical
variable {V U : Type} [AddCommGroup U] [Module ℚ U]
set_option maxHeartbeats 450000
theorem clearList (l : List ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∀ x ∈ l, ∃ t : ℤ, (t : ℚ) = b * x := by
  induction l with
  | nil => exact ⟨1,by decide, by simp⟩
  | cons x l ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨b*x.den, Nat.mul_pos hb x.den_pos, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨↑b*z.num, by rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc,
        Rat.den_mul_eq_num]⟩
    · obtain ⟨k,hk⟩ := h z hz
      refine ⟨k*↑x.den, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hk, mul_right_comm]
theorem intLabels (S : Finset V) (x : V → U) :
    ∃ w : V → ℤ, (∀ a ∈ S, ∀ b ∈ S, w a = w b → x a = x b) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x a + x b = x c → w a + w b = w c := by
  let del := fun ab : V × V => x ab.1 - x ab.2
  obtain ⟨f,hf⟩ := CapAnchorForms101.avoid ℚ ((S ×ˢ S).toList.map del)
  obtain ⟨b,hb,h⟩ := clearList (S.toList.map (fun i => f (x i)))
  have t (i : V) : ∃ z : ℤ, i ∉ S ∨ (z:ℚ) = b * f (x i) := by
    by_cases hi : i ∈ S
    · obtain ⟨z,hz⟩ := h _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi,rfl⟩)
      exact ⟨z,Or.inr hz⟩
    · exact ⟨0,Or.inl hi⟩
  choose w aux using t; have hw := fun i (hi : i∈S) => (aux i).resolve_left (fun hn => hn hi)
  refine ⟨w, ?_, ?_⟩
  · intro i hi j hj he
    have hz := congrArg (fun z : ℤ => (z : ℚ)) he
    simp only [hw i hi,hw j hj] at hz
    by_contra hne
    apply hf _ (List.mem_map.mpr ⟨(i,j), Finset.mem_toList.mpr
      (Finset.mem_product.mpr ⟨hi,hj⟩),rfl⟩) (sub_ne_zero.mpr hne)
    exact (map_sub f _ _).trans (sub_eq_zero.mpr (mul_left_cancel₀ (by positivity) hz))
  · intro i hi j hj k hk he
    have hz : ((w i + w j : ℤ) : ℚ) = (w k : ℚ) := by
      rw [Int.cast_add, hw i hi, hw j hj, hw k hk, ← mul_add, ← map_add, he]
    exact_mod_cast hz
/-- The finite character family k ↦ k·w has uniform nonzero differences. -/
theorem labels (S : Finset V) (x : V → U) (n : ℕ) :
    ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ ∃ w : V → ZMod p,
    (∀ a ∈ S, ∀ b ∈ S, w a = w b → x a = x b) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x a + x b = x c → w a + w b = w c := by
  obtain ⟨z,inj,had⟩ := intLabels S x
  let d := fun ab : V × V => (z ab.2 - z ab.1).natAbs
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (n + (S ×ˢ S).sup d + 1)
  refine ⟨p, by omega, hq, fun i => ↑(z i), ?_, ?_⟩
  · intro a ha b hb he
    apply inj a ha b hb
    by_contra hn
    have hu := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he) (sub_ne_zero.mpr (Ne.symm hn))
    have hd : d (a,b) ≤ (S ×ˢ S).sup d := Finset.le_sup (Finset.mem_product.mpr ⟨ha,hb⟩)
    change (z b - z a).natAbs ≤ _ at hd
    rw [Int.natAbs_natCast] at hu
    omega
  · intro a ha b hb c hc he
    exact (Int.cast_add _ _).symm.trans (congrArg (fun z : ℤ => (z:ZMod p)) (had _ ha _ hb _ hc he))
end CapChar101
end
end

/- CapHJGR101 -/
section
noncomputable section
open Classical Combinatorics
namespace CapHJ101
variable {A B C I J T D : Type}
abbrev Cube (D A I : Type) := Combinatorics.Subspace D A I
def full (I A : Type) : Cube I A I := ⟨Sum.inr, fun i => ⟨i, rfl⟩⟩
def comp (X : Cube I A J) (Y : Cube D A I) : Cube D A J where
  idxFun j := (X.idxFun j).elim Sum.inl Y.idxFun
  proper d := by
    obtain ⟨i, hi⟩ := Y.proper d
    obtain ⟨j, hj⟩ := X.proper i
    exact ⟨j, by simp [hj, hi]⟩
theorem comp_apply (X : Cube I A J) (Y : Cube D A I) (x : D → A) :
    comp X Y x = X (Y x) := by
  funext j
  simp only [Subspace.apply_def, comp]
  cases X.idxFun j <;> rfl
def up (X : Cube I A J) : Cube I (Option A) J where
  idxFun j := (X.idxFun j).map some id
  proper d := by
    obtain ⟨j, hj⟩ := X.proper d
    exact ⟨j, by simp [hj]⟩
theorem up_comp (X : Cube I A J) (Y : Cube D A I) (x : D → Option A) :
    up (comp X Y) x = up X (up Y x) := by
  funext j
  simp only [Subspace.apply_def, up, comp]
  cases X.idxFun j <;> rfl
def filled (x : I → A) : I → Option A := some ∘ x
def fill (a : A) (x : I → Option A) : I → A := fun i => (x i).getD a
theorem up_filled (X : Cube I A J) (x : I → A) :
    up X (filled x) = filled (X x) := by
  funext j
  simp only [Subspace.apply_def, up, filled, Function.comp_apply]
  cases X.idxFun j <;> rfl
theorem fill_up (X : Cube I A J) (x : I → Option A) (a : A) :
    fill a (up X x) = X (fill a x) := by
  funext j
  simp only [Subspace.apply_def, fill, up]
  cases X.idxFun j <;> rfl
def Wild (x : I → Option A) : Prop := ∃ i, x i = none
theorem up_wild (X : Cube I A J) {x : I → Option A} (h : Wild x) :
    Wild (up X x) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := X.proper i
  exact ⟨j, by simp [Subspace.apply_def, up, hj, hi]⟩
def lineComp (X : Cube I A J) (l : Line A I) : Line A J :=
  ⟨up X l.idxFun, up_wild X l.proper⟩
theorem lineComp_apply (X : Cube I A J) (l : Line A I) (a : A) :
    lineComp X l a = X (l a) := fill_up X l.idxFun a
structure Tail (T I A J : Type) where
  idx : J → A ⊕ (T ⊕ I)
  proper : ∀ i, ∃ j, idx j = Sum.inr (Sum.inr i)
def applyTail (Z : Tail T I A J) (u : T → Option A) (v : I → Option A) : J → Option A :=
  fun j => (Z.idx j).elim some (Sum.elim u v)
def inserted (t : T) (W : Cube D (Option A) I) (i : I) : A ⊕ (T ⊕ D) :=
  (W.idxFun i).elim (fun q => q.elim (.inr (.inl t)) Sum.inl) (fun d => .inr (.inr d))
def extend (Z : Tail T I A J) (t : T) (W : Cube D (Option A) I) : Tail T D A J where
  idx j := (Z.idx j).elim Sum.inl (Sum.elim (fun s => .inr (.inl s)) (inserted t W))
  proper d := by
    obtain ⟨i, hi⟩ := W.proper d
    obtain ⟨j, hj⟩ := Z.proper i
    exact ⟨j, by simp [hj, inserted, hi]⟩
def auxWord (t : T) (W : Cube D (Option A) I) (u : T → Option A) (v : D → Option A) :
    I → Option A := fun i => (inserted t W i).elim some (Sum.elim u v)
theorem applyTail_extend (Z : Tail T I A J) (t : T) (W : Cube D (Option A) I)
    (u : T → Option A) (v : D → Option A) :
    applyTail (extend Z t W) u v = applyTail Z u (auxWord t W u v) := by
  funext j
  simp only [applyTail, extend]
  rcases Z.idx j with a|s|i <;> rfl
theorem auxWord_none (t : T) (W : Cube D (Option A) I)
    (u : T → Option A) (v : D → Option A) (ht : u t = none) :
    auxWord t W u v = W v := by
  funext i
  simp only [auxWord, inserted, Subspace.apply_def]
  rcases W.idxFun i with (_|a)|d
  · exact ht
  · rfl
  · rfl
theorem stableList (A C T : Type) [Finite A] [Finite C]
    (us : List (T → Option A)) (hu : ∀ u ∈ us, Wild u) (D : Type) [Fintype D] :
    ∃ J : Type, ∃ _ : Fintype J, ∀ f : (T → Option A) → (J → Option A) → C,
    ∃ Z : Tail T D A J, ∀ u ∈ us, ∀ v w, f u (applyTail Z u v) = f u (applyTail Z u w) := by
  induction us generalizing D with
  | nil =>
    exact ⟨D, inferInstance, fun _ => ⟨⟨fun d => .inr (.inr d), fun d => ⟨d,rfl⟩⟩,
      fun _ h => (List.not_mem_nil h).elim⟩⟩
  | cons u us ih =>
    obtain ⟨t, ht⟩ := hu u (by simp)
    obtain ⟨I, fi, hI⟩ := Subspace.exists_mono_in_high_dimension (Option A) C D
    obtain ⟨J, fj, hJ⟩ := ih (fun u' h => hu u' (by simp [h])) I
    refine ⟨J, fj, fun f => ?_⟩
    obtain ⟨Z, hZ⟩ := hJ f
    obtain ⟨W, c, hW⟩ := hI (fun v => f u (applyTail Z u v))
    refine ⟨extend Z t W, fun x hx v w => ?_⟩
    rw [applyTail_extend, applyTail_extend]
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [auxWord_none _ _ _ _ ht, auxWord_none _ _ _ _ ht]
      exact (hW v).trans (hW w).symm
    · exact hZ _ hx _ _
theorem stable (A C T D : Type) [Fintype A] [Fintype C] [Fintype T] [Fintype D] :
    ∃ J : Type, ∃ _ : Fintype J, ∀ f : (T → Option A) → (J → Option A) → C,
    ∃ Z : Tail T D A J, ∀ u, Wild u → ∀ v w, f u (applyTail Z u v) = f u (applyTail Z u w) := by
  let us : List (T → Option A) := (Finset.univ.filter Wild).toList
  have h : ∀ u, u ∈ us ↔ Wild u := by simp [us]
  obtain ⟨J, fj, hj⟩ := stableList A C T us (fun u => (h u).mp) D
  refine ⟨J, fj, fun f => ?_⟩
  obtain ⟨Z, hZ⟩ := hj f
  exact ⟨Z, fun u hu => hZ u ((h u).mpr hu)⟩
def split (Z : Tail T I A J) (l : Line A T) (S : Cube D A I) : Cube (Unit ⊕ D) A (T ⊕ J) where
  idxFun := Sum.elim
    (fun t => (l.toSubspaceUnit.idxFun t).map id Sum.inl)
    (fun j => (Z.idx j).elim Sum.inl (Sum.elim
      (fun t => (l.toSubspaceUnit.idxFun t).map id Sum.inl)
      (fun i => (S.idxFun i).map id Sum.inr)))
  proper d := by
    cases d with
    | inl u =>
      obtain ⟨t, ht⟩ := l.toSubspaceUnit.proper u
      exact ⟨.inl t, by simp [ht]⟩
    | inr d =>
      obtain ⟨i, hi⟩ := S.proper d
      obtain ⟨j, hj⟩ := Z.proper i
      exact ⟨.inr j, by simp [hj, hi]⟩
def prefixWord (l : Line A T) (a : Option A) : T → Option A :=
  fun t => (l.idxFun t).elim a some
theorem split_apply (Z : Tail T I A J) (l : Line A T) (S : Cube D A I)
    (x : Unit ⊕ D → Option A) :
    up (split Z l S) x =
      Sum.elim (prefixWord l (x (.inl ()))) (applyTail Z (prefixWord l (x (.inl ())))
        (up S (x ∘ Sum.inr))) := by
  funext k
  rcases k with t|j
  · simp only [up, Subspace.apply_def, split, Sum.elim_inl, prefixWord, Line.toSubspaceUnit]
    cases l.idxFun t <;> rfl
  · simp only [up, Subspace.apply_def, split, Sum.elim_inr, applyTail]
    rcases Z.idx j with a|t|i
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, Line.toSubspaceUnit, prefixWord]
      cases l.idxFun t <;> rfl
    · simp only [Sum.elim_inr, Subspace.apply_def]
      cases S.idxFun i <;> rfl
theorem prefix_some (l : Line A T) (a : A) : prefixWord l (some a) = filled (l a) := by
  funext t
  simp only [prefixWord, filled, Function.comp_apply, Line.apply_def]
  cases l.idxFun t <;> rfl
theorem prefix_wild (l : Line A T) : Wild (prefixWord l none) := by
  obtain ⟨t, ht⟩ := l.proper
  exact ⟨t, by simp [prefixWord, ht]⟩
theorem pregr (A C : Type) [Fintype A] [Nonempty A] [Fintype C] (n : ℕ) :
    ∃ I : Type, ∃ _ : Fintype I, Fintype.card I = n ∧
    ∃ J : Type, ∃ _ : Fintype J, ∀ c : (J → Option A) → C, ∃ S : Cube I A J,
    ∃ g : I → C, ∀ x, Wild x → ∃ i, x i = none ∧ c (up S x) = g i := by
  induction n generalizing C with
  | zero =>
    refine ⟨Empty, inferInstance, by simp, Empty, inferInstance,
      fun _ => ⟨full _ _, Empty.elim, fun x h => ?_⟩⟩
    obtain ⟨i, _⟩ := h
    exact Empty.elim i
  | succ n ih =>
    obtain ⟨T, ft, hT⟩ := Line.exists_mono_in_high_dimension A (Fin n → C)
    obtain ⟨I, fi, hi, P, fp, hP⟩ := ih ((T → A) → C)
    obtain ⟨J, fj, hJ⟩ := stable A C T P
    refine ⟨Unit ⊕ I, inferInstance, by simp [hi, Nat.add_comm],
      T ⊕ J, inferInstance, fun c => ?_⟩
    let f := fun u v => c (Sum.elim u v)
    obtain ⟨Z, hz⟩ := hJ f
    obtain ⟨S, g, hg⟩ := hP (fun v a => f (filled a) (applyTail Z (filled a) v))
    let e := Fintype.equivFinOfCardEq hi
    obtain ⟨l, d, hd⟩ := hT (fun a j => g (e.symm j) a)
    let u := prefixWord l none
    let b := f u (applyTail Z u (fun _ => none))
    refine ⟨split Z l S, Sum.elim (fun _ => b) (fun i => d (e i)), fun x hx => ?_⟩
    rw [split_apply]
    cases he : x (.inl ()) with
    | none =>
      exact ⟨.inl (), he, hz _ (prefix_wild l) _ _⟩
    | some a =>
      have hw : Wild (x ∘ Sum.inr) := by
        obtain ⟨i, h⟩ := hx
        rcases i with _|i
        · simp [he] at h
        · exact ⟨i,h⟩
      obtain ⟨i, hi', hc⟩ := hg _ hw
      refine ⟨.inr i, hi', ?_⟩
      rw [prefix_some]
      have eq : g i (l a) = d (e i) := by simpa using congrFun (hd a) (e i)
      exact (congrFun hc (l a)).trans eq
def select (e : D ↪ I) (a : A) : Cube D A I where
  idxFun i := if h : ∃ d, e d = i then Sum.inr h.choose else Sum.inl a
  proper d := by
    have h : ∃ d', e d' = e d := ⟨d, rfl⟩
    exact ⟨e d, by rw [dif_pos h, e.injective h.choose_spec]⟩
theorem select_spec (e : D ↪ I) (a : A) (x : D → Option A) {i : I}
    (hi : up (select e a) x i = none) : ∃ d, e d = i := by
  by_contra hn
  simp [Subspace.apply_def, up, select, hn] at hi
theorem binary_fiber [Fintype I] [Fintype D]
    (h : 2 * Fintype.card D ≤ Fintype.card I) (g : I → Bool) :
    ∃ e : D ↪ I, ∃ b, ∀ d, g (e d) = b := by
  let p := fun i => g i = true
  by_cases hp : Fintype.card D ≤ Fintype.card {i // p i}
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hp
    exact ⟨e.trans (Function.Embedding.subtype p), true, fun d => (e d).property⟩
  · have hq : Fintype.card D ≤ Fintype.card {i // ¬p i} := by
      rw [Fintype.card_subtype_compl]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hq
    exact ⟨e.trans (Function.Embedding.subtype (fun i => ¬p i)), false, fun d =>
      Bool.eq_false_iff.mpr (e d).property⟩
/-- Graham–Rothschild for two-colorings of all wildcard lines. -/
theorem gr (A D : Type) [Fintype A] [Nonempty A] [Fintype D] :
    ∃ J : Type, ∃ _ : Fintype J, ∀ c : (J → Option A) → Bool, ∃ S : Cube D A J,
    ∃ b, ∀ x, Wild x → c (up S x) = b := by
  obtain ⟨I, fi, hi, J, fj, hJ⟩ := pregr A Bool (2 * Fintype.card D)
  refine ⟨J, fj, fun c => ?_⟩
  obtain ⟨S, g, hg⟩ := hJ c
  obtain ⟨e, b, he⟩ := binary_fiber hi.ge g
  let a : A := Classical.arbitrary A
  refine ⟨comp S (select e a), b, fun x hx => ?_⟩
  rw [up_comp]
  obtain ⟨i, hi', h⟩ := hg _ (up_wild (select e a) hx)
  obtain ⟨d, rfl⟩ := select_spec e a x hi'
  exact h.trans (he d)
end CapHJ101
end
end

/- CapHJAv101 -/
section
noncomputable section
open Classical Combinatorics
namespace CapHJ101
variable {A B C I J T D X Y : Type}
def av [Fintype X] (f : X → ℝ) := (∑ x, f x) * (Fintype.card X : ℝ)⁻¹
def bit (p : Prop) : ℝ := if p then 1 else 0
def dens [Fintype X] (P : X → Prop) := av (fun x => bit (P x))
theorem bit_bounds (p : Prop) : 0 ≤ bit p ∧ bit p ≤ 1 := by
  unfold bit
  split <;> simp
theorem bit_le_bit {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simpa [bit, hp] using (bit_bounds q).1
theorem bit_neg (p : Prop) : bit (¬p) = 1 - bit p := by
  by_cases hp : p <;> simp [bit, hp]
section
variable [Fintype X] [Fintype Y]
theorem av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)
theorem av_const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm _ c, mul_assoc, mul_inv_cancel₀ h, mul_one]
theorem av_upper [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : av f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const c)
theorem av_lower [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ av f :=
  (av_const c (X := X)).symm.trans_le (av_mono h)
theorem av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av, Finset.sum_sub_distrib, sub_mul]
theorem av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, add_mul]
theorem av_scale (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f := by
  simp only [av, ← Finset.mul_sum, mul_assoc]
theorem av_swap (f : X → Y → ℝ) :
    av (fun x => av (fun y => f x y)) = av (fun y => av (fun x => f x y)) := by
  simp only [av, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]
theorem av_sum (f : Y → X → ℝ) :
    av (fun x => ∑ y, f y x) = ∑ y, av (f y) := by
  simp only [av, ← Finset.sum_mul]
  rw [Finset.sum_comm]
theorem av_equiv (e : X ≃ Y) (f : Y → ℝ) : av f = av (fun x => f (e x)) := by
  unfold av
  rw [Fintype.card_congr e, Equiv.sum_comp]
theorem av_prod (f : X × Y → ℝ) : av f = av (fun x => av (fun y => f (x,y))) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_mul]
  rw [mul_inv_rev, mul_assoc]
theorem av_pick [Nonempty X] (f : X → ℝ) : ∃ x, av f ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, av_upper fun y => hx y (Finset.mem_univ _)⟩
theorem dens_bounds [Nonempty X] (P : X → Prop) : 0 ≤ dens P ∧ dens P ≤ 1 :=
  ⟨av_lower fun _ => (bit_bounds _).1, av_upper fun _ => (bit_bounds _).2⟩
theorem dens_count (P : X → Prop) [DecidablePred P] : dens P =
    ((Finset.univ.filter P).card : ℝ) * (Fintype.card X : ℝ)⁻¹ := by
  unfold dens av bit
  congr 1
  convert Finset.sum_boole (R:=ℝ) P Finset.univ using 1
  congr 1
  funext x
  by_cases hp : P x <;> simp [hp]
theorem dens_neg [Nonempty X] (P : X → Prop) : dens (fun x => ¬P x) = 1 - dens P := by
  simp only [dens, bit_neg, av_sub, av_const]
theorem av_card [Nonempty X] (f : X → ℝ) :
    av f * (Fintype.card X : ℝ) = ∑ x, f x := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp only [av, mul_assoc, inv_mul_cancel₀ h, mul_one]
theorem av_present [Nonempty X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) (x : X) :
    f x ≤ av f * (Fintype.card X : ℝ) := by
  rw [av_card]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ _)
theorem dens_present [Nonempty X] (P : X → Prop) {x : X} (h : P x) :
    (1 / Fintype.card X : ℝ) ≤ dens P := by
  have k := av_present (fun y => bit (P y)) (fun _ => (bit_bounds _).1) x
  rw [show bit (P x) = 1 from if_pos h] at k
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card X)).2 k
end
theorem av_words [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J] (f : (I ⊕ J → A) → ℝ) :
    av f = av (fun x => av (fun y => f (Sum.elim x y))) := by
  rw [av_equiv (Equiv.sumArrowEquivProdArrow I J A).symm, av_prod]
  rfl
def sectionR (x : I → A) : Cube J A (I ⊕ J) :=
  ⟨Sum.elim (fun i => .inl (x i)) Sum.inr, fun j => ⟨.inr j,rfl⟩⟩
def sectionL (y : J → A) : Cube I A (I ⊕ J) :=
  ⟨Sum.elim Sum.inr (fun j => .inl (y j)), fun i => ⟨.inl i,rfl⟩⟩
theorem sectionR_apply (x : I → A) (y : J → A) : sectionR x y = Sum.elim x y := by
  funext i
  cases i <;> rfl
theorem sectionL_apply (x : I → A) (y : J → A) : sectionL y x = Sum.elim x y := by
  funext i
  cases i <;> rfl
instance finiteLine [Fintype I] [Fintype A] : Fintype (Line A I) :=
  Fintype.ofInjective Line.idxFun (by intro l l' h; cases l; cases l'; congr)
instance finiteCube [Fintype D] [Fintype I] [Fintype A] : Fintype (Cube D A I) :=
  Fintype.ofInjective Subspace.idxFun (by intro l l' h; cases l; cases l'; congr)
theorem av_cover [Fintype X] [Nonempty X] [Fintype Y]
    (P : X → Prop) (Q : Y → X → Prop) (h : ∀ x, P x → ∃ y, Q y x) :
    dens P ≤ ∑ y, dens (Q y) := by
  unfold dens
  rw [← av_sum]
  refine av_mono fun x => ?_
  by_cases hx : P x
  · obtain ⟨y, hy⟩ := h x hx
    exact (bit_le_bit (fun _ => hy : P x → Q y x)).trans
      (Finset.single_le_sum (fun i _ => (bit_bounds (Q i x)).1) (Finset.mem_univ y))
  · rw [show bit (P x) = 0 from if_neg hx]
    exact Finset.sum_nonneg fun _ _ => (bit_bounds _).1
theorem dens_cover [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (P : X → Prop) (Q : Y → X → Prop) (h : ∀ x, P x → ∃ y, Q y x) :
    ∃ y, dens P / (Fintype.card Y : ℝ) ≤ dens (Q y) := by
  obtain ⟨y, hy⟩ := av_pick (fun y => dens (Q y))
  refine ⟨y, le_trans ?_ hy⟩
  rw [div_le_iff₀ (by positivity), av_card]
  exact av_cover P Q h
theorem av_threshold [Fintype X] [Nonempty X] (f : X → ℝ) (hf : ∀ x, f x ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) : av f - b ≤ dens (fun x => b ≤ f x) := by
  have h : av f ≤ av (fun x => bit (b ≤ f x) + b) := by
    refine av_mono fun x => ?_
    by_cases h : b ≤ f x
    · rw [show bit (b ≤ f x) = 1 from if_pos h]
      exact (hf x).trans (le_add_of_nonneg_right hb)
    · rw [show bit (b ≤ f x) = 0 from if_neg h, zero_add]
      exact le_of_not_ge h
  rw [av_add, av_const] at h
  exact sub_le_iff_le_add.mpr h
theorem av_close [Fintype X] [Nonempty X] (f : X → ℝ) {c b : ℝ}
    (hf : ∀ x, f x ≤ c) (h : (c - av f) * (Fintype.card X : ℝ) ≤ b) :
    ∀ x, c - b ≤ f x := by
  intro x
  have k := av_present (fun x => c - f x) (fun i => sub_nonneg.mpr (hf i)) x
  rw [av_sub, av_const] at k
  linarith
theorem missing [Fintype I] [Fintype A] [DecidableEq I] :
    dens (fun x : I → Option A => ¬Wild x) =
      ((Fintype.card A : ℝ) / (Fintype.card A + (1:ℝ))) ^ Fintype.card I := by
  have h : Finset.univ.filter (fun x : I → Option A => ¬Wild x) =
      Finset.univ.image (filled (A := A) (I := I)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hh (i : I) : ∃ a, x i = some a := by
        cases he : x i with
        | none => exact (hx ⟨i,he⟩).elim
        | some a => exact ⟨a,rfl⟩
      choose f hf using hh
      exact ⟨f, funext fun i => (hf i).symm⟩
    · rintro ⟨y, rfl⟩ ⟨i, he⟩
      cases he
  have inj : Function.Injective (filled (A := A) (I := I)) :=
    fun _ _ hh => funext fun i => Option.some.inj (congrFun hh i)
  rw [dens_count, h, Finset.card_image_of_injective _ inj, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_option, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, mul_pow, inv_pow]
theorem few_missing (A I : Type) [Fintype A] [Fintype I] {b : ℝ} (hb : 0 < b) :
    ∃ J : Type, ∃ _ : Fintype J, dens (fun x : I ⊕ J → Option A => ¬Wild x) < b := by
  let r := (Fintype.card A : ℝ) / (Fintype.card A + (1:ℝ))
  have hr : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hb hr
  let _ : DecidableEq (Fin n) := Classical.typeDecidableEq _
  refine ⟨Fin n, inferInstance, ?_⟩
  refine lt_of_eq_of_lt (missing (A:=A) (I:=I ⊕ Fin n)) ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (by unfold r; positivity) hr.le (by omega)) hn
end CapHJ101
end
end

/- CapHJMulti101 -/
section
noncomputable section
open Classical Combinatorics
namespace CapHJ101
local instance (priority := 4000) hjdec (X : Type) : DecidableEq X := fun a b => Classical.propDecidable (a = b)
variable {A B C I J T D X Y : Type}
def forced (A : Type) [Fintype A] (Good : {I : Type} → ((I → A) → Prop) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ I : Type, ∃ _ : Fintype I, ∀ P : (I → A) → Prop, δ ≤ dens P → Good P
def lineSet (P : (I → A) → Prop) := ∃ l : Combinatorics.Line A I, ∀ a, P (l a)
def contains (D : Type) (P : (I → A) → Prop) := ∃ S : Cube D A I, ∀ x, P (S x)
def containsOld (D : Type) (P : (I → Option A) → Prop) :=
  ∃ S : Cube D (Option A) I, ∀ x : D → A, P (S (filled x))
def DHJ (A : Type) [Fintype A] := forced A lineSet
theorem av_dims [Fintype I] [Fintype J] [Fintype A]
    (u : (I ⊕ J → A) → ℝ) :
    av u = av (fun x => av (fun y => u (Sum.elim x y))) := by
  convert av_words u using 1
  congr 1
  exact Subsingleton.elim _ _
def join (l : Line A I) (X : Cube D A J) : Cube (Unit ⊕ D) A (I ⊕ J) where
  idxFun := Sum.elim
    (fun i => (l.toSubspaceUnit.idxFun i).map id Sum.inl)
    (fun j => (X.idxFun j).map id Sum.inr)
  proper e := by
    rcases e with u|d
    · obtain ⟨i,hi⟩ := l.toSubspaceUnit.proper u
      exact ⟨.inl i, by simp [hi]⟩
    · obtain ⟨j,hj⟩ := X.proper d
      exact ⟨.inr j, by simp [hj]⟩
theorem join_apply (l : Line A I) (X : Cube D A J) (x : Unit ⊕ D → A) :
    join l X x = Sum.elim (l (x (.inl ()))) (X (x ∘ Sum.inr)) := by
  funext i
  rcases i with i|j
  · simp only [join, Subspace.apply_def, Sum.elim_inl, Line.toSubspaceUnit, Line.apply_def]
    cases l.idxFun i <;> rfl
  · simp only [join, Subspace.apply_def, Sum.elim_inr]
    cases X.idxFun j <;> rfl
def permute (e : D ≃ I) : Cube D A I :=
  ⟨fun i => .inr (e.symm i), fun d => ⟨e d, by simp⟩⟩
theorem lines_in_many [Fintype A] [Nonempty A] [Fintype I] [Fintype Y] [Nonempty Y]
    (f : (I → A) → Y → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ P : (I → A) → Prop, δ / 2 ≤ dens P → lineSet P)
    (h : δ ≤ av (fun x => dens (f x))) :
    ∃ l : Line A I, (δ / 2) / (Fintype.card (Line A I) : ℝ) ≤
      dens (fun y => ∀ a, f (l a) y) := by
  let g := fun y => dens (fun x => f x y)
  have hm : δ ≤ av g := by
    unfold g dens
    rw [av_swap]
    exact h
  have hn : δ / 2 ≤ dens (fun y => δ / 2 ≤ g y) := by
    apply le_trans _ (av_threshold g (fun y => (dens_bounds _).2) (half_pos hδ).le)
    linarith
  have hn' : ∃ y, δ / 2 ≤ g y := by
    obtain ⟨y, hy⟩ := av_pick g
    exact ⟨y, by linarith⟩
  have ha (y) (hy : δ / 2 ≤ g y) : ∃ l : Line A I, ∀ a, f (l a) y :=
    hi (fun x => f x y) hy
  let _ : Nonempty (Line A I) := ⟨(ha _ hn'.choose_spec).choose⟩
  obtain ⟨l,hl⟩ := dens_cover (fun y => δ / 2 ≤ g y) (fun l : Line A I => fun y => ∀ a, f (l a) y) ha
  exact ⟨l, (div_le_div_of_nonneg_right hn (by positivity)).trans hl⟩
theorem many_aux [Fintype A] [Nonempty A] (h : DHJ A) (n : ℕ) :
    ∃ D : Type, ∃ _ : Fintype D, Fintype.card D = n ∧
      forced A (fun {_} => contains D) := by
  induction n with
  | zero =>
    refine ⟨Empty, inferInstance, by simp, fun δ hδ => ⟨Empty, inferInstance, fun P hP => ?_⟩⟩
    obtain ⟨x,hx⟩ := av_pick (fun y => bit (P y))
    have hp : P x := by
      by_contra hh
      rw [show bit (P x) = 0 from if_neg hh] at hx
      exact (lt_of_lt_of_le hδ (hP.trans hx)).false
    exact ⟨full _ _, fun y => (Subsingleton.elim x (full _ _ y) : x = full Empty A y) ▸ hp⟩
  | succ n ih =>
    obtain ⟨D, fd, hd, hD⟩ := ih
    refine ⟨Unit ⊕ D, inferInstance, by simp [hd, Nat.add_comm], fun δ hδ => ?_⟩
    obtain ⟨I, fi, hi⟩ := h (δ/2) (half_pos hδ)
    by_cases hC : Nonempty (Line A I)
    · obtain ⟨J, fj, hj⟩ := hD ((δ/2) / (Fintype.card (Line A I) : ℝ)) (by positivity)
      refine ⟨I ⊕ J, inferInstance, fun P hP => ?_⟩
      unfold dens at hP
      rw [av_dims] at hP
      obtain ⟨l, hl⟩ := lines_in_many (fun x y => P (Sum.elim x y)) hδ hi hP
      obtain ⟨X,hX⟩ := hj _ hl
      refine ⟨join l X, fun x => ?_⟩
      rw [join_apply]
      exact hX _ _
    · refine ⟨I, fi, fun P hP => ?_⟩
      obtain ⟨l,_⟩ := hi P (by linarith)
      exact (hC ⟨l⟩).elim
theorem many [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D] :
    forced A (fun {_} => contains D) := by
  obtain ⟨I, fi, hi, hI⟩ := many_aux h (Fintype.card D)
  intro δ hδ
  obtain ⟨J, fj, hJ⟩ := hI δ hδ
  refine ⟨J, fj, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hJ P hP
  let e := Fintype.equivOfCardEq hi.symm
  exact ⟨comp S (permute e), fun x => by rw [comp_apply]; exact hS _⟩
def inherited (A : Type) (G : {I : Type} → ((I → A) → Prop) → Prop) : Prop :=
  ∀ {I J : Type} (S : Cube I A J) (P : (J → A) → Prop), G (fun x => P (S x)) → G P
def possible (A : Type) [Fintype A] (G : {I : Type} → ((I → A) → Prop) → Prop) (r : ℝ) :=
  ∀ I : Type, ∀ _ : Fintype I, ∃ P : (I → A) → Prop, ¬G P ∧ r ≤ dens P
def peak (A : Type) [Fintype A] (G : {I : Type} → ((I → A) → Prop) → Prop) (r : ℝ) :=
  (∀ ε : ℝ, 0 < ε → possible A G (r - ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J : Type, ∃ _ : Fintype J,
      ∀ P : (J → A) → Prop, ¬G P → dens P ≤ r + ε)
theorem peak_of_not_forced [Fintype A] [Nonempty A]
    {G : {I : Type} → ((I → A) → Prop) → Prop} (hf : ¬forced A G) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ peak A G δ := by
  unfold forced at hf
  push Not at hf
  obtain ⟨d, hd, hx⟩ := hf
  let s : Set ℝ := {r | possible A G r}
  have hm : d ∈ s := by
    intro I fi
    obtain ⟨P, hp, h⟩ := hx I fi
    exact ⟨P,h,hp⟩
  have bd : ∀ r ∈ s, r ≤ 1 := by
    intro r hr
    obtain ⟨P, _, h⟩ := hr Unit inferInstance
    exact h.trans (dens_bounds P).2
  have hb : BddAbove s := ⟨1, bd⟩
  have hs : s.Nonempty := ⟨d,hm⟩
  refine ⟨sSup s, lt_of_lt_of_le hd (le_csSup hb hm), csSup_le hs bd, ?_, ?_⟩
  · intro ε hε I fi
    obtain ⟨r, hr, hk⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ hε)
    obtain ⟨P,hp,h⟩ := hr I fi
    exact ⟨P,hp,hk.le.trans h⟩
  · intro ε hε
    by_contra h
    push Not at h
    have hh : sSup s + ε ∈ s := by
      intro J fj
      obtain ⟨P,hp,h⟩ := h J fj
      exact ⟨P,hp,h.le⟩
    exact not_le.mpr (lt_add_of_pos_right _ hε) (le_csSup hb hh)
theorem peak_fibers [Fintype A] [Nonempty A]
    {G : {I : Type} → ((I → A) → Prop) → Prop} (her : inherited A G)
    {δ : ℝ} (hp : peak A G δ) (I : Type) [Fintype I] {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ P : (I ⊕ J → A) → Prop,
      ¬G P ∧ ∀ x, δ - ε ≤ dens (fun y => P (Sum.elim x y)) := by
  let c := (Fintype.card (I → A) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let d := ε / (2 * c)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨J, fj, hJ⟩ := hp.2 d hd
  obtain ⟨P, hP, hu⟩ := hp.1 d hd (I ⊕ J) inferInstance
  refine ⟨J, fj, P, hP, ?_⟩
  let f := fun x : I → A => dens (fun y : J → A => P (Sum.elim x y))
  have hf : ∀ x, f x ≤ δ + d := by
    intro x
    refine hJ _ (fun h => hP (her (sectionR x) P ?_))
    simp only [sectionR_apply]
    exact h
  unfold dens at hu
  rw [av_dims] at hu
  change δ - d ≤ av f at hu
  have hh : (δ + d - av f) * c ≤ ε := calc
    _ ≤ (2 * d) * c := mul_le_mul_of_nonneg_right (by linarith) hc.le
    _ = ε := by
      rw [mul_comm 2, mul_assoc]
      exact div_mul_cancel₀ ε (by positivity)
  intro x
  exact (sub_le_sub_left (show ε - d ≤ ε from sub_le_self _ hd.le) δ).trans
    (by linarith [av_close f hf hh x] : δ - (ε - d) ≤ f x)
theorem lineSet_inherited (A : Type) : inherited A lineSet := by
  intro I J S P h
  obtain ⟨l, hl⟩ := h
  exact ⟨lineComp S l, fun a => by rw [lineComp_apply]; exact hl a⟩
theorem old_inherited (A D : Type) : inherited (Option A) (fun {_} => containsOld D) := by
  intro I J S P h
  obtain ⟨l, hl⟩ := h
  exact ⟨comp S l, fun a => by rw [comp_apply]; exact hl a⟩
theorem old [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D] :
    forced (Option A) (fun {_} => containsOld D) := by
  by_contra hf
  obtain ⟨δ, hδ, _, hp⟩ := peak_of_not_forced hf
  obtain ⟨I, fi, hI⟩ := many h D (δ/2) (half_pos hδ)
  obtain ⟨J, fj, P, hP, hh⟩ := peak_fibers (old_inherited _ _) hp I (half_pos hδ)
  let f := fun y : J → Option A => dens (fun x : I → A => P (Sum.elim (filled x) y))
  have hm : δ/2 ≤ av f := by
    unfold f dens
    rw [av_swap]
    refine av_lower fun x => ?_
    exact (show δ/2 ≤ δ - δ/2 by linarith).trans (hh (filled x))
  obtain ⟨y, hy⟩ := av_pick f
  obtain ⟨S, hS⟩ := hI _ (hm.trans hy)
  apply hP
  refine ⟨comp (sectionL y) (up S), fun x => ?_⟩
  rw [comp_apply, up_filled, sectionL_apply]
  exact hS x
end CapHJ101
end
end

/- CapHJTile101 -/
section
noncomputable section
open Classical Combinatorics
namespace CapHJ101
local instance (priority := 4000) pivotDec (X : Type) : DecidableEq X := fun a b => Classical.propDecidable (a = b)
variable {A B C I J T D X Y : Type}
set_option maxHeartbeats 600000
def insensitive (a : A) (E : (I → Option A) → Prop) : Prop :=
  ∀ x y, fill a x = fill a y → (E x ↔ E y)
def cap (D : Type) [Fintype D] [Fintype B] (f : (I → B) → ℝ) : Prop :=
  ∀ S : Cube D B I, av (fun x => f (S x)) ≤ 0
def mask (E : X → Prop) (f : X → ℝ) (x : X) : ℝ := if E x then f x else 0
theorem mask_bound {f : X → ℝ} (hf : ∀ x, f x ≤ 1) (E : X → Prop) (x : X) :
    mask E f x ≤ bit (E x) := by
  by_cases hx : E x <;> simp [mask, bit, hx, hf x]
theorem av_mask [Fintype X] [Nonempty X] {f : X → ℝ} (hf : ∀ x, f x ≤ 1)
    (E : X → Prop) : av (mask E f) ≤ dens E :=
  av_mono (mask_bound hf E)
theorem av_pay [Fintype X] (f : X → ℝ) (E : X → Prop) (c : ℝ) :
    av (mask E (fun x => f x - c)) = av (mask E f) - c * dens E := by
  have h : mask E (fun x => f x - c) = fun x => mask E f x - c * bit (E x) := by
    funext x
    by_cases hx : E x <;> simp [mask, bit, hx]
  rw [h, av_sub, av_scale]
  rfl
theorem Ins_sub {E : (I → Option A) → Prop} {a : A} (h : insensitive a E)
    (S : Cube D (Option A) I) : insensitive a (fun z => E (S z)) := by
  intro x y hxy
  apply h
  funext i
  simp only [fill, Subspace.apply_def]
  rcases S.idxFun i with c|j
  · rfl
  · exact congrFun hxy j
theorem cap_sub [Fintype D] [Fintype B] {f : (I → B) → ℝ} (h : cap D f)
    (S : Cube J B I) : cap D (fun z => f (S z)) := by
  intro T
  simpa only [comp_apply] using h (comp S T)
theorem present_space [Fintype A] [Fintype I]
    (a : A) (E : (I → Option A) → Prop) (h : insensitive a E)
    (hc : containsOld D E) : contains D E := by
  obtain ⟨S, hs⟩ := hc
  refine ⟨S, fun x => ?_⟩
  apply (Ins_sub h S (filled (fill a x)) x ?_).mp (hs (fill a x))
  funext i
  rfl
theorem sum_on_cube [Fintype I] [Fintype D] [Fintype B]
    (S : Cube D B I) (f : (I → B) → ℝ) :
    (∑ x, mask (fun x => x ∈ Set.range S) f x) = ∑ y, f (S y) := by
  have h : Function.Injective (⇑S) := by
    intro x y hx
    funext d
    obtain ⟨i, hi⟩ := S.proper d
    simpa only [Subspace.apply_def, hi, Sum.elim_inr] using congrFun hx i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (⇑S))) ?_,
    Finset.sum_image h.injOn]
  · simp [mask]
  · intro x _ hxx
    apply if_neg
    rintro ⟨y,rfl⟩
    exact hxx (Finset.mem_image_of_mem _ (Finset.mem_univ _))
theorem av_penalty [Fintype I] [Fintype D] [Fintype B] [Nonempty B]
    (S : Cube D B I) (f : (I → B) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hc : cap D f) :
    av (mask (fun x => x ∈ Set.range S) (fun x => f x - b)) ≤
      -b * (Fintype.card (I → B) : ℝ)⁻¹ := by
  rw [av_pay]
  have h : av (mask (fun x => x ∈ Set.range S) f) ≤ 0 := by
    unfold av
    rw [sum_on_cube, ← av_card]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hc S) (by positivity)) (by positivity)
  have t := dens_present (fun x => x ∈ Set.range S) (Set.mem_range_self (f := ⇑S) (Classical.arbitrary (D → B)))
  rw [one_div] at t
  linarith [mul_le_mul_of_nonneg_left t hb]
def through (E : (I ⊕ J → B) → Prop) (S : Cube D B I) (y : J → B) :=
  ∀ z, E (Sum.elim (S z) y)
def outside (E : (I ⊕ J → B) → Prop) (S : Cube D B I) (x : I → B) (y : J → B) :=
  E (Sum.elim x y) ∧ ¬(x ∈ Set.range S ∧ through E S y)
theorem Ins_out {E : (I ⊕ J → Option A) → Prop} {a : A} (h : insensitive a E)
    (S : Cube D (Option A) I) (x : I → Option A) : insensitive a (outside E S x) := by
  intro y y' he
  have u (x' : I → Option A) : E (Sum.elim x' y) ↔ E (Sum.elim x' y') := by
    apply h
    funext j
    rcases j with i|i
    · rfl
    · exact congrFun he i
  unfold outside through
  exact and_congr (u x) (not_congr (and_congr Iff.rfl (forall_congr' fun _ => u _)))
theorem dense_through [Fintype A] [Fintype I] [Fintype J] [Fintype D]
    [Nonempty (Cube D (Option A) I)] {a : A} {b : ℝ} (hb : 0 < b)
    (hi : ∀ P : (I → Option A) → Prop, b / 2 ≤ dens P → containsOld D P)
    (E : (I ⊕ J → Option A) → Prop) (he : insensitive a E) (hm : b ≤ dens E) :
    ∃ S : Cube D (Option A) I, (b / 2) / (Fintype.card (Cube D (Option A) I) : ℝ) ≤
       dens (through E S) := by
  let g := fun y : J → Option A => dens (fun x : I → Option A => E (Sum.elim x y))
  have h : b ≤ av g := by
    unfold dens at hm
    rw [av_dims, av_swap] at hm
    exact hm
  have hn : b / 2 ≤ dens (fun y => b / 2 ≤ g y) :=
    le_trans (by linarith : b / 2 ≤ av g - b / 2)
      (av_threshold g (fun _ => (dens_bounds _).2) (half_pos hb).le)
  have ha (y) (hy : b / 2 ≤ g y) : ∃ S, through E (D := D) S y := by
    have hp := Ins_sub he (sectionL y)
    simp only [sectionL_apply] at hp
    exact present_space a _ hp (hi _ hy)
  obtain ⟨S,hS⟩ := dens_cover (fun y => b / 2 ≤ g y) (through E) ha
  exact ⟨S, (div_le_div_of_nonneg_right hn (by positivity)).trans hS⟩
theorem decomposition [Fintype I] [Fintype J] [Fintype D] [Fintype B] [Nonempty B]
    (S : Cube D B I) (f : (I ⊕ J → B) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hc : cap D f)
    (E : (I ⊕ J → B) → Prop) :
    av (mask E (fun x => f x - b)) ≤
      av (fun x => av (mask (outside E S x) (fun y => f (Sum.elim x y) - b))) +
        (-b * (Fintype.card (I → B) : ℝ)⁻¹) * dens (through E S) := by
  let r := fun x y => mask (outside E S x) (fun y => f (Sum.elim x y) - b) y
  let q := fun x y => if through E S y then mask (fun x => x ∈ Set.range S)
    (fun x => f (Sum.elim x y) - b) x else 0
  have h (x y) : mask E (fun z => f z - b) (Sum.elim x y) = r x y + q x y := by
    by_cases hu : through E S y
    · by_cases hx : x ∈ Set.range S
      · obtain ⟨d,rfl⟩ := hx
        have he : E (Sum.elim (S d) y) := hu d
        simp [r,q,mask,outside,hu,he]
      · simp only [r,q,mask,outside,hu,hx,↓reduceIte,not_false_eq_true,and_true,add_zero]
    · simp [r,q,mask,outside,hu]
  rw [av_dims]
  simp only [h, av_add]
  apply add_le_add le_rfl
  rw [av_swap]
  unfold dens
  rw [← av_scale]
  refine av_mono fun y => ?_
  by_cases hu : through E S y
  · have hh := cap_sub hc (sectionL y)
    simp only [sectionL_apply] at hh
    simp only [hu, ↓reduceIte, bit, mul_one]
    exact av_penalty S _ hb hh
  · simp [hu,bit,av_const]
theorem tileAux [Fintype A] [Fintype I] [Fintype D] [Nonempty (Cube D (Option A) I)]
    {b α : ℝ} (hb : 0 < b)
    (hi : ∀ P : (I → Option A) → Prop, b / 2 ≤ dens P → containsOld D P)
    (ha : α = b * (Fintype.card (I → Option A) : ℝ)⁻¹ *
      ((b / 2) / (Fintype.card (Cube D (Option A) I) : ℝ))) (n : ℕ) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ a : A, ∀ E : (J → Option A) → Prop,
      insensitive a E → ∀ f : (J → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
        av (mask E (fun z => f z - b)) ≤ max b (1 - n * α) := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ E _ f hf _ => ?_⟩
    exact (av_mask (fun z => (sub_le_self _ hb.le).trans (hf z)) E).trans
      ((dens_bounds E).2.trans (by simp))
  | succ n ih =>
    obtain ⟨J, fj, hj⟩ := ih
    refine ⟨I ⊕ J, inferInstance, fun a E he f hf hc => ?_⟩
    by_cases hm : b ≤ dens E
    · obtain ⟨S,hs⟩ := dense_through hb hi E he hm
      refine (decomposition S f hb.le hc E).trans ?_
      have k : av (fun x => av (mask (outside E S x) (fun y => f (Sum.elim x y) - b))) ≤
          max b (1 - n * α) := by
        refine av_upper fun x => hj a _ (Ins_out he S x) (fun y => f (Sum.elim x y)) (fun _ => hf _) ?_
        simpa only [sectionR_apply] using cap_sub hc (sectionR x)
      have hα : 0 ≤ α := by rw [ha]; positivity
      have hp := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ b * (Fintype.card (I → Option A) : ℝ)⁻¹ by positivity)
      rw [← ha] at hp
      rw [Nat.cast_succ, neg_mul, neg_mul]
      rcases max_choice b (1 - n * α) with h|h
      · rw [h] at k
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [h] at k
        exact le_trans (by linarith) (le_max_right _ _)
    · exact (av_mask (fun z => (sub_le_self _ hb.le).trans (hf z)) E).trans
        ((le_of_not_ge hm).trans (le_max_left _ _))
theorem tile [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ a : A, ∀ E : (J → Option A) → Prop,
      insensitive a E → ∀ f : (J → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
        av (mask E f) ≤ ε := by
  let b := min (ε/2) 1
  have hb : 0 < b := lt_min (half_pos hε) zero_lt_one
  have hb' : b ≤ 1 := min_le_right _ _
  obtain ⟨I, fi, hi⟩ := old h D (b/2) (half_pos hb)
  have hpos : b/2 ≤ dens (fun _ : I → Option A => True) := by
    simp only [dens,bit,↓reduceIte,av_const]
    linarith
  obtain ⟨S,_⟩ := hi _ hpos
  let _ : Nonempty (Cube D (Option A) I) := ⟨S⟩
  let α := b * (Fintype.card (I → Option A) : ℝ)⁻¹ *
      ((b / 2) / (Fintype.card (Cube D (Option A) I) : ℝ))
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / α)
  obtain ⟨J, fj, hj⟩ := tileAux (α := α) hb hi rfl n
  refine ⟨J, fj, fun a E he f hf hc => ?_⟩
  have hp := hj a E he f hf hc
  rw [av_pay, max_eq_left (by linarith [(div_lt_iff₀ ha).mp hn] : 1 - n * α ≤ b)] at hp
  linarith [mul_le_mul_of_nonneg_left (dens_bounds E).2 hb.le,
    show b ≤ ε/2 from min_le_left _ _]
end CapHJ101
end
end

/- CapHJControl101 -/
section
noncomputable section
open Classical Combinatorics
namespace CapHJ101
attribute [local instance 4000] CapHJ101.pivotDec
variable {A B C I J T D X Y : Type}
set_option maxHeartbeats 600000
def omitted (l : List A) (E : A → X → Prop) (x : X) := ¬ ∀ a ∈ l, E a x
theorem mask_omitted (l : List A) (E : A → X → Prop) (a : A) (f : X → ℝ) :
    mask (omitted (a :: l) E) f =
      fun z => mask (fun z => ¬E a z) f z + mask (E a) (mask (omitted l E) f) z := by
  funext z
  by_cases h : E a z <;> simp [mask, omitted, h]
theorem tube [Fintype A] [Nonempty A] [Fintype I] [Fintype D]
    (h : DHJ A) (l : List A) {ε : ℝ} (hε : 0 < ε)
    (ih : ∀ E : A → (I → Option A) → Prop, (∀ a, insensitive a (E a)) →
      ∀ f : (I → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
      av (mask (omitted l E) f) ≤ ε)
    (hi : ∀ f : (I → Option A) → ℝ, cap D f → av f ≤ 0) (a : A) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ E : A → (J → Option A) → Prop, (∀ i, insensitive i (E i)) →
      ∀ f : (J → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
      av (mask (omitted (a :: l) E) f) ≤ 3 * ε := by
  obtain ⟨J, fj, hj⟩ := tile h I hε
  refine ⟨J, fj, fun E he f hf hc => ?_⟩
  have hk : cap I f := fun S => hi _ (cap_sub hc S)
  have hE : insensitive a (fun z => ¬E a z) :=
    fun x y hxy => not_congr (he a x y hxy)
  have hm := hj _ _ hE f hf hk
  let g := mask (omitted l E) f
  have hg : cap I (fun z => g z - ε) := by
    intro S
    rw [av_sub, av_const]
    apply sub_nonpos.mpr
    exact ih (fun i z => E i (S z)) (fun i => Ins_sub (he i) S)
      _ (fun _ => hf _) (cap_sub hc S)
  have hb : ∀ z, g z - ε ≤ 1 := fun z => (sub_le_self _ hε.le).trans
    ((mask_bound hf _ z).trans (bit_bounds _).2)
  have hp := hj _ _ (he a) _ hb hg
  rw [av_pay] at hp
  rw [mask_omitted, av_add]
  unfold g at hp
  linarith [mul_le_mul_of_nonneg_left (dens_bounds (E a)).2 hε.le]
def controls (A I D : Type) [Fintype A] [Fintype I] [Fintype D] (l : List A) (ε : ℝ) :=
  ∀ E : A → (I → Option A) → Prop, (∀ i, insensitive i (E i)) →
    ∀ f : (I → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
      av (mask (omitted l E) f) ≤ ε
theorem grow [Fintype A] [Fintype I] [Fintype D] [Fintype J]
    {l : List A} {ε : ℝ} (h : controls A I D l ε) : controls A (I ⊕ J) D l ε := by
  intro E he f hf hc
  rw [av_dims, av_swap]
  refine av_upper fun y => ?_
  let S := sectionL (I := I) y
  have hk := h (fun i z => E i (S z)) (fun i => Ins_sub (he i) S)
    (fun z => f (S z)) (fun z => hf _) (cap_sub hc S)
  simp only [S, sectionL_apply] at hk
  exact hk
theorem tubes [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D]
    (l : List A) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Type, ∃ _ : Fintype I, controls A I D l ε ∧
      (∀ f : (I → Option A) → ℝ, cap D f → av f ≤ 0) := by
  induction l generalizing ε with
  | nil =>
    refine ⟨D, inferInstance, fun E _ f _ _ => ?_, fun f hc => hc (full _ _)⟩
    refine av_upper fun z => ?_
    simp [mask, omitted, hε.le]
  | cons a l ih =>
    have hb : 0 < ε / 3 := by positivity
    obtain ⟨I, fi, hi, hi'⟩ := ih hb
    obtain ⟨J, fj, hj⟩ := tube h l hb hi hi' a
    rw [show 3 * (ε/3) = ε by ring] at hj
    refine ⟨J ⊕ D, inferInstance, grow (I:=J) hj, fun f hc => ?_⟩
    rw [av_dims]
    refine av_upper fun x => ?_
    simpa only [sectionR_apply] using hc (sectionR x)
theorem core [Fintype A] [Nonempty A] (h : DHJ A) (D T : Type) [Fintype D] [Fintype T]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Type, ∃ _ : Fintype I, controls A I D (Finset.univ.toList) ε ∧
      Nonempty (Cube T A I) ∧ dens (fun x : I → Option A => ¬Wild x) < ε := by
  obtain ⟨K,fk,hk,_⟩ := tubes h D Finset.univ.toList hε
  obtain ⟨J,fj,hj⟩ := few_missing A (K ⊕ T) hε
  refine ⟨(K ⊕ T) ⊕ J, inferInstance, grow (grow hk), ?_, ?_⟩
  · let a := Classical.arbitrary A
    exact ⟨comp (sectionL (fun _ : J => a)) (sectionR (fun _ : K => a))⟩
  · convert hj using 1
    congr 1
    exact Subsingleton.elim _ _
def event (P : (I → Option A) → Y → Prop) (x : I → Option A) (y : Y) : Prop :=
  ∀ a : A, P (filled (fill a x)) y
theorem frequency [Fintype A] [Nonempty A] (h : DHJ A)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : Type, ∃ _ : Fintype T, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ Y : Type, ∀ _ : Fintype Y, ∀ _ : Nonempty Y, ∀ P : (T → Option A) → Y → Prop,
        (∀ x, δ / 2 ≤ dens (P x)) →
        ∃ x, Wild x ∧ θ ≤ dens (event P x) := by
  have hp : 0 < δ/2 := half_pos hδ
  obtain ⟨T,ft,ht⟩ := h ((δ/2)/2) (half_pos hp)
  have hp' : (δ/2)/2 ≤ dens (fun _ : T → A => True) := by
    simp only [dens, bit, ↓reduceIte, av_const]
    linarith
  let _ : Nonempty (Line A T) := ⟨(ht _ hp').choose⟩
  let θ := ((δ/2)/2) / (Fintype.card (Line A T) : ℝ)
  refine ⟨T, ft, min 1 θ, lt_min zero_lt_one (by unfold θ; positivity),
    min_le_left _ _, fun Y fy ny P hP => ?_⟩
  obtain ⟨l,hl⟩ := lines_in_many (fun x y => P (filled x) y) hp ht
    (av_lower (fun x => hP (filled x)))
  exact ⟨l.idxFun, l.proper, (min_le_right _ _).trans hl⟩
theorem monochromate [Fintype A] [Nonempty A] [Fintype I] [Fintype T]
    (X : Cube T A I) {δ θ : ℝ}
    (ht : ∀ Y : Type, ∀ _ : Fintype Y, ∀ _ : Nonempty Y, ∀ P : (T → Option A) → Y → Prop,
        (∀ x, δ / 2 ≤ dens (P x)) →
        ∃ x, Wild x ∧ θ ≤ dens (event P x)) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ Y : Type, ∀ _ : Fintype Y, ∀ _ : Nonempty Y,
    ∀ P : (J → Option A) → Y → Prop, (∀ x, δ / 2 ≤ dens (P x)) →
      ∃ S : Cube I A J, ∀ x, Wild x → θ ≤ dens (event (fun z => P (up S z)) x) := by
  obtain ⟨J,fj,hj⟩ := gr A I
  refine ⟨J,fj,fun Y fy ny P hP => ?_⟩
  let c := fun x => decide (θ ≤ dens (event P x))
  obtain ⟨S,b,hS⟩ := hj c
  have transfer {D : Type} (W : Cube D A J) (x : D → Option A) :
      event P (up W x) = event (fun z => P (up W z)) x := by
    funext y
    simp only [event, fill_up, up_filled]
  obtain ⟨x,hx,hl⟩ := ht Y fy ny (fun z => P (up (comp S X) z)) (fun z => hP _)
  rw [← transfer, up_comp] at hl
  have hb : b = true := (hS _ (up_wild X hx)).symm.trans (decide_eq_true hl)
  refine ⟨S, fun z hz => ?_⟩
  rw [← transfer]
  exact of_decide_eq_true ((hS z hz).trans hb)
end CapHJ101
end
end

/- CapHJDense101 -/
section
noncomputable section
open Classical Combinatorics
namespace CapHJ101
attribute [local instance 4000] CapHJ101.pivotDec
variable {A B C I J T D X Y : Type}
set_option maxHeartbeats 600000
def overlap (P : (I → Option A) → Prop) (x : I → Option A) :=
  ∀ a : A, P (filled (fill a x))
theorem line_of_overlap {P : (I → Option A) → Prop} {x : I → Option A}
    (hx : Wild x) (hp : P x) (he : overlap P x) : lineSet P := by
  let l : Line A I := ⟨x, hx⟩
  refine ⟨l.map some, fun a => ?_⟩
  cases a with
  | some a =>
    rw [Line.map_apply]
    exact he a
  | none =>
    have hh : l.map some none = x := by
      funext i
      simp only [Line.apply_def, Line.map, l]
      cases x i <;> rfl
    rwa [hh]
theorem squeeze [Fintype A] [Fintype I] [Fintype D]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hc : controls A I D Finset.univ.toList ε)
    (ht : dens (fun x : I → Option A => ¬Wild x) < ε)
    (P : (I → Option A) → Prop) (hp : ¬lineSet P)
    (hf : ∀ S : Cube D (Option A) I, dens (fun z => P (S z)) ≤ δ + ε) :
    dens P + δ * dens (overlap P) ≤ δ + 3 * ε := by
  let E := fun (a : A) (x : I → Option A) => P (filled (fill a x))
  let l := (Finset.univ (α:=A)).toList
  have he (a : A) : insensitive a (E a) := by
    intro x y hxy
    unfold E
    rw [hxy]
  have om : omitted l E = fun x => ¬overlap P x := by
    funext x
    simp [omitted, l, E, overlap]
  have hcap : cap D (fun x => bit (P x) - (δ + ε)) := by
    intro S
    rw [av_sub, av_const]
    exact sub_nonpos.mpr (hf S)
  have hm := hc E he _ (fun x => (sub_le_self _ (add_pos hδ hε).le).trans (bit_bounds _).2) hcap
  rw [av_pay, om, dens_neg] at hm
  have hb : dens P ≤ av (mask (fun x => ¬overlap P x) (fun x => bit (P x))) +
      dens (fun x : I → Option A => ¬ Wild x) := by
    unfold dens
    rw [← av_add]
    refine av_mono fun x => ?_
    by_cases h : overlap P x
    · simp only [mask, h, not_true_eq_false, ↓reduceIte, zero_add]
      exact bit_le_bit (fun p hw => hp (line_of_overlap hw p h))
    · simp only [mask, h, not_false_eq_true, ↓reduceIte]
      exact le_add_of_nonneg_right (bit_bounds _).1
  linarith [mul_nonneg hε.le (dens_bounds (overlap P)).1]
theorem squeeze_many [Fintype A] [Fintype I] [Fintype D] [Fintype Y] [Nonempty Y]
    {δ ε θ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hθε : 2 * ε ≤ θ)
    (hc : controls A I D Finset.univ.toList ε)
    (ht : dens (fun x : I → Option A => ¬Wild x) < ε)
    (P : (I → Option A) → Y → Prop) (hp : ∀ y, ¬lineSet (fun x => P x y))
    (hf : ∀ y, ∀ S : Cube D (Option A) I, dens (fun z => P (S z) y) ≤ δ + ε)
    (hw : ∀ x, Wild x → θ ≤ dens (event P x)) (hθ : θ ≤ 1)
    (hu : ∀ x, δ - ε ≤ dens (P x)) : δ * θ ≤ 8 * ε := by
  let f := fun y => dens (fun x => P x y)
  let g := fun y => dens (fun x => event P x y)
  have hn : av (fun y => f y + δ * g y) ≤ δ + 3 * ε :=
    av_upper fun y => squeeze hδ hε hc ht (fun x => P x y) (hp y) (hf y)
  rw [av_add, av_scale] at hn
  have hf' : δ - ε ≤ av f := by
    unfold f dens
    rw [av_swap]
    exact av_lower hu
  have hg : θ / 2 ≤ av g := by
    unfold g dens
    rw [av_swap]
    have m : av (fun x : I → Option A => θ - bit (¬Wild x)) ≤ av (fun x => dens (event P x)) := by
      apply av_mono
      intro x
      by_cases hx : Wild x
      · simpa [bit,hx] using hw x hx
      · rw [show bit (¬Wild x) = 1 from if_pos hx]
        exact (sub_nonpos.mpr hθ).trans (dens_bounds _).1
    rw [av_sub, av_const] at m
    unfold dens at ht
    exact le_trans (by linarith) m
  linarith [mul_le_mul_of_nonneg_left hg hδ.le]
theorem successor [Fintype A] [Nonempty A] (h : DHJ A) : DHJ (Option A) := by
  by_contra hf
  obtain ⟨δ, hδ, hδ', hp⟩ := peak_of_not_forced (G := lineSet) hf
  obtain ⟨T, ft, θ, hθ, hθ', hT⟩ := frequency h hδ hδ'
  let ε := δ * θ / 16
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : 2 * ε ≤ θ := by
    unfold ε
    linarith [mul_le_mul_of_nonneg_right hδ' hθ.le]
  have hsmall' : δ / 2 ≤ δ - ε := by
    unfold ε
    linarith [mul_le_mul_of_nonneg_left hθ' hδ.le]
  obtain ⟨D,fd,hd⟩ := hp.2 ε hε
  obtain ⟨I,fi,hc,⟨X⟩,ht⟩ := core h D T hε
  obtain ⟨J,fj,hJ⟩ := monochromate X hT
  obtain ⟨K,fk,P,hP,hu⟩ := peak_fibers (lineSet_inherited _) hp J hε
  obtain ⟨S,hS⟩ := hJ (K → Option A) inferInstance inferInstance
    (fun x y => P (Sum.elim x y)) (fun x => hsmall'.trans (hu x))
  let Q := fun x y => P (Sum.elim (up S x) y)
  have hq (y : K → Option A) : ¬lineSet (fun x => Q x y) := by
    intro hs
    apply hP
    apply lineSet_inherited _ (comp (sectionL y) (up S))
    simp only [comp_apply, sectionL_apply]
    exact hs
  have hb (y : K → Option A) (V : Cube D (Option A) I) :
      dens (fun z => Q (V z) y) ≤ δ + ε :=
    hd _ (fun hh => hq y (lineSet_inherited _ V _ hh))
  have hb' := squeeze_many hδ hε hsmall hc ht Q hq hb hS hθ' (fun x => hu (up S x))
  unfold ε at hb'
  linarith [mul_pos hδ hθ]
theorem relabel [Fintype A] [Fintype B] (h : DHJ A) (e : A ≃ B) : DHJ B := by
  intro δ hδ
  obtain ⟨I,fi,hi⟩ := h δ hδ
  refine ⟨I,fi,fun P hp => ?_⟩
  let E := Equiv.arrowCongr (Equiv.refl I) e
  have hd : δ ≤ dens (fun x => P (e ∘ x)) := by
    unfold dens at *
    rw [av_equiv E] at hp
    exact hp
  obtain ⟨l, hl⟩ := hi _ hd
  refine ⟨l.map e, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [Line.map_apply]
  exact hl a
theorem singleton : DHJ Unit := by
  intro δ hδ
  refine ⟨Unit, inferInstance, fun P hp => ?_⟩
  obtain ⟨x,hx⟩ := av_pick (fun x => bit (P x))
  have hc : P x := by
    by_contra hn
    rw [show bit (P x) = 0 from if_neg hn] at hx
    exact (lt_of_lt_of_le hδ (hp.trans hx)).false
  refine ⟨Line.diagonal _ _, fun a => ?_⟩
  exact (Subsingleton.elim x (Line.diagonal Unit Unit a)) ▸ hc
theorem alphabet (n : ℕ) :
    ∃ A : Type, ∃ _ : Fintype A, Nonempty A ∧ Fintype.card A = n+1 ∧ DHJ A := by
  induction n with
  | zero => exact ⟨Unit,inferInstance,inferInstance,by simp,singleton⟩
  | succ _ ih =>
    obtain ⟨B,fb,hb,hc,hd⟩ := ih
    exact ⟨Option B, inferInstance, inferInstance, by simp [hc], successor hd⟩
/-- The finite density Hales–Jewett theorem, with arbitrary finite nonempty alphabet. -/
theorem densityHJ (A : Type) [Fintype A] [Nonempty A] :
    ∀ δ : ℝ, 0 < δ → ∃ I : Type, ∃ _ : Fintype I, ∀ P : (I → A) → Prop,
      δ ≤ dens P → ∃ l : Line A I, ∀ a, P (l a) := by
  obtain ⟨B,fb,_,hc,hd⟩ := alphabet (Fintype.card A - 1)
  have h : Fintype.card B = Fintype.card A := by
    rw [hc, Nat.sub_add_cancel (Fintype.card_pos (α := A))]
  exact relabel hd (Fintype.equivOfCardEq h)
end CapHJ101
end
end

/- CapHJGrid101 -/
section
noncomputable section
open Classical Combinatorics CapHJ101
namespace CapHJGrid101
variable {A I X G : Type}
set_option maxHeartbeats 650000
section
variable [AddCommGroup G] [Fintype I]
def offset (φ : A → G) (w : I → A) := ∑ i, φ (w i)
def stepCount (l : Line A I) := (Finset.univ.filter (fun i => l.idxFun i = none)).card
def combBase (φ : A → G) (l : Line A I) : G :=
  ∑ i, (l.idxFun i).elim 0 φ
theorem step_bounds (l : Line A I) : 0 < stepCount l ∧ stepCount l ≤ Fintype.card I := by
  obtain ⟨i, hi⟩ := l.proper
  exact ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
    Finset.card_le_univ _⟩
theorem offset_line (φ : A → G) (l : Line A I) (a : A) :
    offset φ (l a) = combBase φ l + stepCount l • φ a := by
  unfold offset combBase stepCount
  rw [← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : l.idxFun i <;> simp [h]
def model (φ : A → G) (P : G → Prop) (k : ℕ) (g : G) :=
  ∀ a, P (g + k • φ a)
theorem shift_dens [Fintype G] (P : G → Prop) (b : G) :
    dens (fun g => P (g+b)) = dens P :=
  (av_equiv (Equiv.addRight b) (fun g => bit (P g))).symm
theorem shift_line [Fintype G] (P : G → Prop) (φ : A → G) (l : Line A I) :
    dens (fun g => ∀ a, P (g + offset φ (l a))) = dens (model φ P (stepCount l)) := by
  rw [← shift_dens (model φ P (stepCount l)) (combBase φ l)]
  simp only [model, offset_line, add_assoc]
end
theorem scale [Fintype X] [Nonempty X] (P : X → Prop) (c : ℕ) [DecidablePred P]
    (hc : 0 < c) :
    (1 / (c:ℝ) ≤ dens P) ↔ Fintype.card X ≤ c * (Finset.univ.filter P).card := by
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  have hcr : 0 < (c : ℝ) := by positivity
  rw [dens_count, ← div_eq_mul_inv, div_le_div_iff₀ hcr hx, one_mul, mul_comm _ (c:ℝ)]
  norm_cast
theorem frequent (A : Type) [Fintype A] [Nonempty A] (c : ℕ) (hc : 0 < c) :
    ∃ m B : ℕ, 0 < B ∧ ∀ G : Type, ∀ _ : AddCommGroup G, ∀ _ : Fintype G, ∀ φ : A → G,
      ∀ P : G → Prop, 1 / (c : ℝ) ≤ dens P →
        ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ 1 / (B : ℝ) ≤ dens (model φ P k) := by
  let δ : ℝ := 1 / c
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 : δ ≤ 1 := (div_le_one (by positivity : 0 < (c : ℝ))).mpr (by exact_mod_cast hc)
  obtain ⟨I, fi, hi⟩ := densityHJ A (δ / 2) (half_pos hδ)
  have htrue : δ / 2 ≤ dens (fun _ : I → A => True) := by
    simp only [dens, bit, ↓reduceIte, av_const]
    linarith
  let _ : Nonempty (Line A I) := ⟨(hi _ htrue).choose⟩
  refine ⟨Fintype.card I, c * 2 * Fintype.card (Line A I), by positivity,
    fun G _ _ φ P hp => ?_⟩
  obtain ⟨l,hl⟩ := lines_in_many (Y:=G) (fun w g => P (g + offset φ w)) hδ hi
    (av_lower (fun w => by rw [shift_dens]; exact hp))
  rw [shift_line] at hl
  refine ⟨stepCount l, (step_bounds l).1, (step_bounds l).2, ?_⟩
  unfold δ at hl
  simpa only [Nat.cast_mul, Nat.cast_ofNat, div_div_eq_mul_div, div_div] using hl
abbrev Torus (N : ℕ) := ZMod N × ZMod N
def advance {N : ℕ} (z : ZMod N) (k i : ℕ) : ZMod N := z + ↑(2 * k * i)
def anchor (t : ℕ) {N : ℕ} (P : Torus N → Prop) (k : ℕ) (g : Torus N) :=
  ∀ i j : Fin t, P (advance g.1 k i.val, advance g.2 k j.val)
/-- Many translates, **one** common step; no prime or divisibility condition on the torus. -/
theorem abundance (t c : ℕ) [NeZero t] (hc : 0 < c) :
    ∃ m B : ℕ, 0 < B ∧ ∀ N : ℕ, ∀ _ : NeZero N, ∀ P : Torus N → Prop,
      ∀ _ : DecidablePred P, N^2 ≤ c * (Finset.univ.filter P).card →
        ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ ∃ A : Finset (Torus N), N^2 ≤ B * A.card ∧
          ∀ g ∈ A, anchor t P k g := by
  obtain ⟨m,B,hB,hm⟩ := frequent (Fin t × Fin t) c hc
  refine ⟨m,B,hB,fun N _ P _ hp => ?_⟩
  have hc' : Fintype.card (Torus N) = N^2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [← hc', ← scale P c hc] at hp
  let φ := fun p : Fin t × Fin t => ((↑(2 * p.1.val), ↑(2 * p.2.val)) : Torus N)
  obtain ⟨k,hk,hk',h⟩ := hm (Torus N) inferInstance inferInstance φ P hp
  rw [scale _ B hB, hc'] at h
  refine ⟨k,hk,hk',_,h,fun g hg i j => ?_⟩
  have hi := (Finset.mem_filter.mp hg).2 (i,j)
  have he : g + k • φ (i,j) = (advance g.1 k i.val, advance g.2 k j.val) := by
    apply Prod.ext
    · change g.1 + k • ((↑(2 * i.val)) : ZMod N) = advance g.1 k i.val
      simp only [advance, nsmul_eq_mul, Nat.cast_mul]
      ring
    · change g.2 + k • ((↑(2 * j.val)) : ZMod N) = advance g.2 k j.val
      simp only [advance, nsmul_eq_mul, Nat.cast_mul]
      ring
  rwa [he] at hi
end CapHJGrid101
end
end

