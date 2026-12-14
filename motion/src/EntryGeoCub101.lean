import EntryGeoHJ101
/- CapBin101 -/
section
namespace CapBin101
open Classical
noncomputable section
variable {p n : ℕ} [NeZero p] [NeZero n]
set_option maxHeartbeats 600000
def bin (n : ℕ) (x : ZMod p) : ZMod n := ↑(n * x.val / p)
theorem cast_wrap (n : ℕ) [NeZero n] (x y : ZMod p) :
    bin n (x+y) = ↑(n * (x.val + y.val) / p) := by
  unfold bin
  by_cases h : x.val + y.val < p
  · rw [ZMod.val_add_of_lt h]
  · have hk : x.val + y.val = (x+y).val + p := by
      rw [ZMod.val_add_of_le (not_lt.mp h), Nat.sub_add_cancel (not_lt.mp h)]
    rw [hk, Nat.mul_add, Nat.mul_comm n p, Nat.add_mul_div_left _ _ (NeZero.pos p),
      Nat.cast_add, ZMod.natCast_self, add_zero]
theorem carry (n : ℕ) [NeZero n] (x y : ZMod p) :
    ∃ t : Fin 2, bin n (x+y) = bin n x + bin n y + ↑t.val := by
  rw [cast_wrap, Nat.mul_add, Nat.add_div (NeZero.pos p), Nat.cast_add, Nat.cast_add]
  split
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
theorem bin_val (n : ℕ) [NeZero n] (x : ZMod p) :
    (bin n x).val = n * x.val / p :=
  ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos n)))
theorem bin_gap {x y : ZMod p} (h : bin n x = bin n y) :
    x.val - y.val ≤ p/n := by
  have he := congrArg ZMod.val h
  rw [bin_val,bin_val] at he
  rw [Nat.le_div_iff_mul_le (NeZero.pos n), Nat.mul_comm, Nat.mul_sub]
  have h1 := Nat.div_add_mod (n*x.val) p
  have h2 := Nat.div_add_mod (n*y.val) p
  rw [he] at h1
  have h3 := Nat.mod_lt (n*x.val) (NeZero.pos p)
  omega
theorem capacity (z : ZMod n) (S : Finset (ZMod p))
    (hS : ∀ x ∈ S, bin n x = z) : S.card ≤ p / n + 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image S ZMod.val h
  rw [← Finset.card_range (p / n + 1)]
  refine Finset.card_le_card_of_injOn (fun x : ZMod p => x.val - y.val) ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bin_gap ((hS x hx).trans (hS y hy).symm)))
  · intro x hx w hw he
    have a := hmin x hx
    have b := hmin w hw
    exact ZMod.val_injective p (by change x.val - y.val = w.val - y.val at he; omega)
variable {V E : Type}
def sealed (n : ℕ) (S : Finset V) (w : V → ZMod p) (k : ZMod p) (x : V) : Prop :=
  ∀ y ∈ S, ∀ i j : Fin 2, bin n (k*w x) - ↑i.val = bin n (k*w y) - ↑j.val → w x = w y
def defects (n : ℕ) (S : Finset V) (w : V → ZMod p) (x : V) : Finset (ZMod p) :=
  Finset.univ.filter (fun k => ¬sealed n S w k x)
def hits (n : ℕ) (d : ZMod p) (t : Fin 2 × Fin 2 × Fin 2) : Finset (ZMod p) :=
  Finset.univ.filter (fun k => d ≠ 0 ∧
    bin n (k*d) = (↑t.1.val : ZMod n) - ↑t.2.1.val - ↑t.2.2.val)
theorem hits_bound [Fact p.Prime] (d : ZMod p) (t : Fin 2 × Fin 2 × Fin 2) :
    (hits n d t).card ≤ p/n + 1 := by
  by_cases hd : d = 0
  · simp [hits,hd]
  let e := Equiv.mulRight₀ d hd
  rw [← Finset.card_image_of_injective _ e.injective]
  refine capacity (n:=n) (↑t.1.val - ↑t.2.1.val - ↑t.2.2.val) _ ?_
  intro z hz
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_filter.mp hk).2.2
theorem defects_bound [Fact p.Prime] (S : Finset V) (w : V → ZMod p) (x : V) :
    (defects n S w x).card ≤ S.card * (8*(p/n+1)) := by
  let bad := fun y => Finset.univ.biUnion (hits n (w x - w y))
  have bdy (y) : (bad y).card ≤ 8*(p/n+1) := by
    have h := Finset.card_biUnion_le_card_mul Finset.univ (hits n (w x - w y))
      (p/n+1) (fun t _ => hits_bound _ _)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_biUnion_le_card_mul S bad _ (fun y _ => bdy y))
  intro k hk
  have h := (Finset.mem_filter.mp hk).2
  unfold sealed at h
  push Not at h
  obtain ⟨y,hy,i,j,he,hne⟩ := h
  obtain ⟨u,hu⟩ := carry n (k * (w x - w y)) (k * w y)
  rw [mul_sub,sub_add_cancel] at hu
  refine Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_biUnion.mpr
    ⟨(i,j,u), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hne, ?_⟩⟩⟩
  change bin n (k * (w x - w y)) = (↑i.val : ZMod n) - ↑j.val - ↑u.val
  rw [hu] at he
  rw [mul_sub]
  linear_combination he
def live (n : ℕ) (S : Finset V) (w : V → ZMod p) (a b c : E → V) (k : ZMod p) (e : E) :=
  sealed n S w k (a e) ∧ sealed n S w k (b e) ∧ sealed n S w k (c e)
theorem survival [Fact p.Prime] (S : Finset V) (w : V → ZMod p)
    (a b c : E → V) (e : E) (hn : 128*S.card ≤ n) (hp : n ≤ p) :
    p ≤ 2 * (Finset.univ.filter (fun k => live n S w a b c k e)).card := by
  let U := defects n S w (a e)
  let V' := defects n S w (b e)
  let W := defects n S w (c e)
  let R := fun k => live n S w a b c k e
  have sub : Finset.univ.filter (fun k => ¬R k) ⊆ U ∪ V' ∪ W := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    simp only [U,V',W,defects,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold R live at h
    tauto
  have hu : (Finset.univ.filter (fun k => ¬R k)).card ≤ U.card + V'.card + W.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have ha : U.card ≤ S.card * (8*(p/n+1)) := defects_bound S w _
  have hb : V'.card ≤ S.card * (8*(p/n+1)) := defects_bound S w _
  have hc : W.card ≤ S.card * (8*(p/n+1)) := defects_bound S w _
  have hn' : 128 * (S.card * (p/n+1)) ≤ 2 * p := calc
    _ = (128 * S.card) * (p/n+1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ n * (p/n+1) := Nat.mul_le_mul_right _ hn
    _ ≤ 2 * p := by rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le p n; omega
  have hall : (Finset.univ.filter R).card + (Finset.univ.filter (fun k => ¬R k)).card = p := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have t : S.card * (8*(p/n+1)) = 8 * (S.card * (p/n+1)) := Nat.mul_left_comm _ _ _
  change p ≤ 2 * (Finset.univ.filter R).card
  omega
theorem select_many (L : Finset E) (R : ZMod p → E → Prop)
    (h : ∀ e ∈ L, p ≤ 2 * (Finset.univ.filter (fun k => R k e)).card) :
    ∃ k, L.card ≤ 2 * (L.filter (R k)).card := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => (L.filter (R k)).card) Finset.univ_nonempty
  refine ⟨k, Nat.le_of_mul_le_mul_right ?_ (NeZero.pos p)⟩
  calc
    L.card * p = ∑ _e ∈ L, p := by simp
    _ ≤ ∑ e ∈ L, 2 * (Finset.univ.filter (fun k => R k e)).card :=
      Finset.sum_le_sum h
    _ = ∑ j : ZMod p, 2 * (L.filter (R j)).card := by
      have he (s : Finset E) (R : E → Prop) :
          (s.filter R).card = ∑ e ∈ s, if R e then 1 else 0 := by simp
      have he' (R : ZMod p → Prop) :
          (Finset.univ.filter R).card = ∑ j, if R j then 1 else 0 := by simp
      simp only [he, he', Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j : ZMod p, 2 * (L.filter (R k)).card := by
      apply Finset.sum_le_sum
      exact fun j hj => Nat.mul_le_mul_left _ (hk j hj)
    _ = 2 * (L.filter (R k)).card * p := by
      rw [Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul,mul_comm]
theorem survive [Fact p.Prime] (S : Finset V) (L : Finset E)
    (w : V → ZMod p) (a b c : E → V) (hn : 128*S.card ≤ n) (hp : n ≤ p) :
    ∃ k : ZMod p, ∃ F : Finset E, F ⊆ L ∧ L.card ≤ 2 * F.card ∧
      ∀ e ∈ F, live n S w a b c k e := by
  obtain ⟨k,hk⟩ := select_many L (live n S w a b c) (fun e _ => survival S w a b c e hn hp)
  exact ⟨k,L.filter (live n S w a b c k), Finset.filter_subset _ _, hk,
    fun _ he => (Finset.mem_filter.mp he).2⟩
end
end CapBin101
end

/- CapNet101 -/
section
namespace CapNet101
open Classical CapBin101 CapHJGrid101
noncomputable section
variable {V E U : Type} {p n : ℕ}
set_option maxHeartbeats 800000
structure Family (L : Finset E) (S : Finset V) (a b c : E → V) : Prop where
  va : ∀ e ∈ L, a e ∈ S
  vb : ∀ e ∈ L, b e ∈ S
  vc : ∀ e ∈ L, c e ∈ S
  pair : ∀ e ∈ L, ∀ f ∈ L, a e = a f → b e = b f → e = f
variable {L : Finset E} {S : Finset V} {a b c : E → V}
structure Labels [Add U] (L : Finset E) (a b c : E → V) (x : V → U) : Prop where
  ia : ∀ e ∈ L, ∀ f ∈ L, x (a e) = x (a f) → a e = a f
  ib : ∀ e ∈ L, ∀ f ∈ L, x (b e) = x (b f) → b e = b f
  ic : ∀ e ∈ L, ∀ f ∈ L, x (c e) = x (c f) → c e = c f
  add : ∀ e ∈ L, x (a e) + x (b e) = x (c e)
structure Board (L : Finset E) (a b c : E → V) (n : ℕ) where
  nodes : Finset (Torus n)
  edge : Torus n → E
  mem : ∀ x ∈ nodes, edge x ∈ L
  ra : ∀ x ∈ nodes, ∀ y ∈ nodes, a (edge x) = a (edge y) ↔ x.1 = y.1
  rb : ∀ x ∈ nodes, ∀ y ∈ nodes, b (edge x) = b (edge y) ↔ x.2 = y.2
  rc : ∀ x ∈ nodes, ∀ y ∈ nodes, c (edge x) = c (edge y) ↔ x.1 + x.2 = y.1 + y.2
theorem reduce [AddCommGroup U] [Module ℚ U] {x : V → U}
    (H : Family L S a b c) (h : Labels L a b c x) (n : ℕ) :
    ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ ∃ w : V → ZMod p, Labels L a b c w := by
  obtain ⟨p,hp,hq,w,hi,ha⟩ := CapChar101.labels S x n
  exact ⟨p,hp,hq,w,fun i h1 j h2 he => h.ia _ h1 _ h2 (hi _ (H.va i h1) _ (H.va j h2) he),
    fun i h1 j h2 he => h.ib _ h1 _ h2 (hi _ (H.vb i h1) _ (H.vb j h2) he),
    fun i h1 j h2 he => h.ic _ h1 _ h2 (hi _ (H.vc i h1) _ (H.vc j h2) he),
    fun e he => ha _ (H.va e he) _ (H.vb e he) _ (H.vc e he) (h.add e he)⟩
theorem split (L : Finset E) (Q : E → Fin 2 → Prop) (h : ∀ e ∈ L, ∃ i, Q e i) :
    ∃ i : Fin 2, ∃ T : Finset E, T ⊆ L ∧ L.card ≤ 2 * T.card ∧ ∀ e ∈ T, Q e i := by
  let S := L.filter (fun e => Q e 0)
  let T := L.filter (fun e => Q e 1)
  have sub : L ⊆ S ∪ T := by
    intro e he
    obtain ⟨i,hi⟩ := h e he
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he,hi⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he,hi⟩))
  have h' := (Finset.card_le_card sub).trans (Finset.card_union_le S T)
  by_cases hS : L.card ≤ 2 * S.card
  · exact ⟨0,S,Finset.filter_subset _ _,hS,fun _ he => (Finset.mem_filter.mp he).2⟩
  · exact ⟨1,T,Finset.filter_subset _ _,by omega,fun _ he => (Finset.mem_filter.mp he).2⟩
theorem board_of_bins [Nonempty E] (H : Family L S a b c)
    (F : Finset E) (hF : F ⊆ L) (g : V → ZMod n) (r : ZMod n)
    (ia : ∀ i ∈ F, ∀ j ∈ F, g (a i) = g (a j) → a i = a j)
    (ib : ∀ i ∈ F, ∀ j ∈ F, g (b i) = g (b j) → b i = b j)
    (ic : ∀ i ∈ F, ∀ j ∈ F, g (c i) = g (c j) → c i = c j)
    (hc : ∀ e ∈ F, g (c e) = g (a e) + g (b e) + r) :
    ∃ B : Board L a b c n, F.card = B.nodes.card := by
  let φ : E → Torus n := fun e => (g (a e),g (b e))
  have inj : Set.InjOn φ F := by
    intro i hi j hj he
    exact H.pair i (hF hi) j (hF hj) (ia i hi j hj (congrArg Prod.fst he))
      (ib i hi j hj (congrArg Prod.snd he))
  have ex (x : Torus n) : ∃ e, x ∉ F.image φ ∨ e ∈ F ∧ φ e = x := by
    by_cases hx : x ∈ F.image φ
    · obtain ⟨e,he,h⟩ := Finset.mem_image.mp hx
      exact ⟨e,Or.inr ⟨he,h⟩⟩
    · exact ⟨Classical.arbitrary E,Or.inl hx⟩
  choose f aux using ex; have hf := fun x (hx : x ∈ F.image φ) => (aux x).resolve_left (fun hn => hn hx)
  have jx (x y) (hx : x ∈ F.image φ) (hy : y ∈ F.image φ) :
      f x ∈ F ∧ f y ∈ F ∧ φ (f x) = x ∧ φ (f y) = y :=
    ⟨(hf x hx).1, (hf y hy).1, (hf x hx).2, (hf y hy).2⟩
  refine ⟨⟨F.image φ, f, fun x hx => hF (hf x hx).1, ?_, ?_, ?_⟩,
    (Finset.card_image_iff.mpr inj).symm⟩
  · intro x hx y hy
    obtain ⟨ha,hb,hx',hy'⟩ := jx x y hx hy
    rw [← show g (a (f x)) = x.1 from congrArg Prod.fst hx',
      ← show g (a (f y)) = y.1 from congrArg Prod.fst hy']
    exact ⟨congrArg g, ia _ ha _ hb⟩
  · intro x hx y hy
    obtain ⟨ha,hb,hx',hy'⟩ := jx x y hx hy
    rw [← show g (b (f x)) = x.2 from congrArg Prod.snd hx',
      ← show g (b (f y)) = y.2 from congrArg Prod.snd hy']
    exact ⟨congrArg g, ib _ ha _ hb⟩
  · intro x hx y hy
    obtain ⟨ha,hb,hx',hy'⟩ := jx x y hx hy
    have t (z) (hz : z ∈ F.image φ) : g (c (f z)) = z.1 + z.2 + r := by
      rw [hc _ (hf z hz).1]
      exact congrArg (fun w : Torus n => w.1+w.2+r) (hf z hz).2
    exact ⟨fun e => add_right_cancel ((t _ hx).symm.trans ((congrArg g e).trans (t _ hy))),
      fun e => ic _ ha _ hb ((t _ hx).trans ((congrArg (fun z => z+r) e).trans (t _ hy).symm))⟩
theorem board [Nonempty E] [AddCommGroup U] [Module ℚ U] [NeZero n] {x : V → U}
    (H : Family L S a b c) (h : Labels L a b c x) (hn : 128 * S.card ≤ n) :
    ∃ B : Board L a b c n, L.card ≤ 4 * B.nodes.card := by
  obtain ⟨p,hp,hpr,w,hW⟩ := reduce H h n
  let _ : Fact p.Prime := ⟨hpr⟩
  obtain ⟨k,F,hF,hL,hM⟩ := survive S L w a b c hn hp
  let g := fun z => bin n (k * w z)
  have add (e) (he : e ∈ F) : ∃ i : Fin 2, g (c e) = g (a e) + g (b e) + ↑i.val := by
    unfold g
    rw [← hW.add e (hF he), mul_add]
    exact carry _ _ _
  obtain ⟨i,T,hT,ht,he⟩ := split F _ add
  have iso (u v) (hu : sealed n S w k u) (hv : v ∈ S) (eq : g u = g v) : w u = w v :=
    hu v hv 0 0 (congrArg (fun z : ZMod n => z - ↑(0 : Fin 2).val) eq)
  obtain ⟨B,hB⟩ := board_of_bins H T (hT.trans hF) g (↑i.val)
    (fun _ hu _ hv eq => hW.ia _ (hF (hT hu)) _ (hF (hT hv))
      (iso _ _ (hM _ (hT hu)).1 (H.va _ (hF (hT hv))) eq))
    (fun _ hu _ hv eq => hW.ib _ (hF (hT hu)) _ (hF (hT hv))
      (iso _ _ (hM _ (hT hu)).2.1 (H.vb _ (hF (hT hv))) eq))
    (fun _ hu _ hv eq => hW.ic _ (hF (hT hu)) _ (hF (hT hv))
      (iso _ _ (hM _ (hT hu)).2.2 (H.vc _ (hF (hT hv))) eq)) he
  exact ⟨B, by omega⟩
def spot (g : Torus n) (k i j : ℕ) : Torus n := (advance g.1 k i, advance g.2 k j)
structure Patches (L : Finset E) (a b c : E → V) (t n : ℕ) extends Board L a b c n where
  anchors : Finset (Torus n)
  k : ℕ
  pos : 0 < k
  nowrap : 4 * k * t < n
  valid : ∀ g ∈ anchors, ∀ i j : Fin t, spot g k i.val j.val ∈ nodes
theorem patches [AddCommGroup U] [Module ℚ U] (t J : ℕ) [NeZero t] :
    ∃ B M : ℕ, 0 < B ∧ ∀ {L : Finset E} {S : Finset V} {a b c : E → V} {x : V → U},
      Family L S a b c → Labels L a b c x → M ≤ S.card → S.card^2 ≤ J * L.card →
      ∃ P : Patches L a b c t (128*S.card), (128*S.card)^2 ≤ B * P.anchors.card := by
  obtain ⟨m,B,hB,hm⟩ := abundance t (128^2 * (J+1) * 4) (by positivity)
  refine ⟨B, 4*m*t+1, hB, ?_⟩
  intro L S a b c x H h hS hL
  have hs : 0 < S.card := by omega
  let _ : NeZero (128*S.card) := ⟨by positivity⟩
  have hl : 0 < L.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at hL
    exact (Nat.not_le.mpr (pow_pos hs _)) hL
  let _ : Nonempty E := ⟨(Finset.card_pos.mp hl).choose⟩
  obtain ⟨Z,hZ⟩ := board (n:=128*S.card) H h (le_refl _)
  have hb : (128*S.card)^2 ≤ 128^2 * (J+1) * 4 * Z.nodes.card := calc
    _ = 128^2 * S.card^2 := mul_pow _ _ _
    _ ≤ 128^2 * ((J+1) * (4 * Z.nodes.card)) :=
      Nat.mul_le_mul_left _ (hL.trans (Nat.mul_le_mul (by omega) hZ))
    _ = _ := by ring
  let Q := fun g => g ∈ Z.nodes
  have hz : Finset.univ.filter Q = Z.nodes := by ext; simp [Q]
  obtain ⟨k,hk,hk',G,hG,hh⟩ := hm (128*S.card) inferInstance Q inferInstance (by rwa [hz])
  refine ⟨⟨Z,G,k,hk,?_,hh⟩,hG⟩
  have := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 4 hk')
  omega
theorem diag (g : Torus n) (k i j : ℕ) :
    (spot g k i j).1 + (spot g k i j).2 = advance (g.1 + g.2) k (i+j) := by
  simp only [spot,advance,Nat.cast_mul,Nat.cast_add]
  ring
theorem advance_eq [NeZero n] (z : ZMod n) {k t i j : ℕ} (hp : 0 < k)
    (h : 4 * k * t < n) (hi : i ≤ 2*t) (hj : j ≤ 2*t) :
    advance z k i = advance z k j ↔ i = j := by
  have le {v} (hv : v ≤ 2*t) : 2 * k * v < n := calc
    _ ≤ 2 * k * (2 * t) := Nat.mul_le_mul_left _ hv
    _ = 4 * k * t := by ring
    _ < n := h
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  have u := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast_of_lt (le hi), ZMod.val_natCast_of_lt (le hj)] at u
  exact Nat.eq_of_mul_eq_mul_left (by positivity) u
end
end CapNet101
end

/- CapCub101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 1600000
abbrev Pt := Fin 3 → ℝ
abbrev Form := Pt → ℝ
abbrev Space := Submodule ℝ Form
theorem vec2 (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl
def line (a : Fin 3 → ℝ) (x : Pt) : ℝ :=
  a 0 * x 0 +
  a 1 * x 1 +
  a 2 * x 2
def lineMap : (Fin 3 → ℝ) →ₗ[ℝ] Form where
  toFun := line
  map_add' := by intros; ext; simp only [line, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [line, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring
def L : Space := lineMap.range
instance : FiniteDimensional ℝ L := Module.Finite.range lineMap
theorem lineInj : Function.Injective lineMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  have h0 : line a ![1,0,0] = 0 := congrFun h ![1,0,0]
  have h1 : line a ![1,1,0] = 0 := congrFun h ![1,1,0]
  have h2 : line a ![1,0,1] = 0 := congrFun h ![1,0,1]
  norm_num [line, vec2] at h0 h1 h2
  ext j
  fin_cases j
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith
theorem dimL : finrank ℝ L = 3 := by
  unfold L
  rw [LinearMap.finrank_range_of_inj lineInj, finrank_pi, Fintype.card_fin]
def quad (a : Fin 6 → ℝ) (x : Pt) : ℝ :=
  a 0 * x 0 * x 0 +
  a 1 * x 0 * x 1 +
  a 2 * x 0 * x 2 +
  a 3 * x 1 * x 1 +
  a 4 * x 1 * x 2 +
  a 5 * x 2 * x 2
def quadMap : (Fin 6 → ℝ) →ₗ[ℝ] Form where
  toFun := quad
  map_add' := by intros; ext; simp only [quad, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [quad, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring
def Q : Space := quadMap.range
instance : FiniteDimensional ℝ Q := Module.Finite.range quadMap
theorem quadInj : Function.Injective quadMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  have h0 : quad a ![1,0,0] = 0 := congrFun h ![1,0,0]
  have h1 : quad a ![1,1,0] = 0 := congrFun h ![1,1,0]
  have h2 : quad a ![1,0,1] = 0 := congrFun h ![1,0,1]
  have h3 : quad a ![1,2,0] = 0 := congrFun h ![1,2,0]
  have h4 : quad a ![1,1,1] = 0 := congrFun h ![1,1,1]
  have h5 : quad a ![1,0,2] = 0 := congrFun h ![1,0,2]
  norm_num [quad, vec2] at h0 h1 h2 h3 h4 h5
  ext j
  fin_cases j
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith
  · change a 3 = 0; linarith
  · change a 4 = 0; linarith
  · change a 5 = 0; linarith
theorem dimQ : finrank ℝ Q = 6 := by
  unfold Q
  rw [LinearMap.finrank_range_of_inj quadInj, finrank_pi, Fintype.card_fin]
def cube (a : Fin 10 → ℝ) (x : Pt) : ℝ :=
  a 0 * x 0 * x 0 * x 0 +
  a 1 * x 0 * x 0 * x 1 +
  a 2 * x 0 * x 0 * x 2 +
  a 3 * x 0 * x 1 * x 1 +
  a 4 * x 0 * x 1 * x 2 +
  a 5 * x 0 * x 2 * x 2 +
  a 6 * x 1 * x 1 * x 1 +
  a 7 * x 1 * x 1 * x 2 +
  a 8 * x 1 * x 2 * x 2 +
  a 9 * x 2 * x 2 * x 2
def cubeMap : (Fin 10 → ℝ) →ₗ[ℝ] Form where
  toFun := cube
  map_add' := by intros; ext; simp only [cube, Pi.add_apply]; ring
  map_smul' := by intros; ext; simp only [cube, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring
def C : Space := cubeMap.range
instance : FiniteDimensional ℝ C := Module.Finite.range cubeMap
theorem cubeInj : Function.Injective cubeMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  have h0 : cube a ![1,0,0] = 0 := congrFun h ![1,0,0]
  have h1 : cube a ![1,1,0] = 0 := congrFun h ![1,1,0]
  have h2 : cube a ![1,0,1] = 0 := congrFun h ![1,0,1]
  have h3 : cube a ![1,2,0] = 0 := congrFun h ![1,2,0]
  have h4 : cube a ![1,1,1] = 0 := congrFun h ![1,1,1]
  have h5 : cube a ![1,0,2] = 0 := congrFun h ![1,0,2]
  have h6 : cube a ![1,3,0] = 0 := congrFun h ![1,3,0]
  have h7 : cube a ![1,2,1] = 0 := congrFun h ![1,2,1]
  have h8 : cube a ![1,1,2] = 0 := congrFun h ![1,1,2]
  have h9 : cube a ![1,0,3] = 0 := congrFun h ![1,0,3]
  norm_num [cube, vec2] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  ext j
  fin_cases j
  · change a 0 = 0; linarith
  · change a 1 = 0; linarith
  · change a 2 = 0; linarith
  · change a 3 = 0; linarith
  · change a 4 = 0; linarith
  · change a 5 = 0; linarith
  · change a 6 = 0; linarith
  · change a 7 = 0; linarith
  · change a 8 = 0; linarith
  · change a 9 = 0; linarith
theorem dimC : finrank ℝ C = 10 := by
  unfold C
  rw [LinearMap.finrank_range_of_inj cubeInj, finrank_pi, Fintype.card_fin]
theorem mulL {p l : Form} (hp : p ∈ L) (hl : l ∈ L) : p * l ∈ Q := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hl
  refine ⟨![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 2 * b 0,
    a 1 * b 1,
    a 1 * b 2 + a 2 * b 1,
    a 2 * b 2],?_⟩
  funext x
  change (a 0 * b 0) * x 0 * x 0 +
    (a 0 * b 1 + a 1 * b 0) * x 0 * x 1 +
    (a 0 * b 2 + a 2 * b 0) * x 0 * x 2 +
    (a 1 * b 1) * x 1 * x 1 +
    (a 1 * b 2 + a 2 * b 1) * x 1 * x 2 +
    (a 2 * b 2) * x 2 * x 2 = line a x * line b x
  unfold line
  ring
theorem mulQ {p l : Form} (hp : p ∈ Q) (hl : l ∈ L) : p * l ∈ C := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hl
  refine ⟨![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 2 * b 0,
    a 1 * b 1 + a 3 * b 0,
    a 1 * b 2 + a 2 * b 1 + a 4 * b 0,
    a 2 * b 2 + a 5 * b 0,
    a 3 * b 1,
    a 3 * b 2 + a 4 * b 1,
    a 4 * b 2 + a 5 * b 1,
    a 5 * b 2],?_⟩
  funext x
  change (a 0 * b 0) * x 0 * x 0 * x 0 +
    (a 0 * b 1 + a 1 * b 0) * x 0 * x 0 * x 1 +
    (a 0 * b 2 + a 2 * b 0) * x 0 * x 0 * x 2 +
    (a 1 * b 1 + a 3 * b 0) * x 0 * x 1 * x 1 +
    (a 1 * b 2 + a 2 * b 1 + a 4 * b 0) * x 0 * x 1 * x 2 +
    (a 2 * b 2 + a 5 * b 0) * x 0 * x 2 * x 2 +
    (a 3 * b 1) * x 1 * x 1 * x 1 +
    (a 3 * b 2 + a 4 * b 1) * x 1 * x 1 * x 2 +
    (a 4 * b 2 + a 5 * b 1) * x 1 * x 2 * x 2 +
    (a 5 * b 2) * x 2 * x 2 * x 2 = quad a x * line b x
  unfold quad line
  ring
theorem addL {l : Form} (hl : l ∈ L) (x y : Pt) : l (x+y) = l x + l y := by
  obtain ⟨a, rfl⟩ := hl
  change line a (x+y) = line a x + line a y
  simp only [line, Pi.add_apply]
  ring
theorem subL {l : Form} (hl : l ∈ L) (x y : Pt) : l (x-y) = l x - l y := by
  obtain ⟨a, rfl⟩ := hl
  change line a (x-y) = line a x - line a y
  simp only [line, Pi.sub_apply]
  ring
theorem paraQ {q : Form} (hq : q ∈ Q) (x y : Pt) :
    q (x+y) + q (x-y) = 2*q x + 2*q y := by
  obtain ⟨a, rfl⟩ := hq
  change quad a (x+y) + quad a (x-y) = 2*quad a x + 2*quad a y
  simp only [quad, Pi.add_apply, Pi.sub_apply]
  ring
theorem nzPoint {P : Form} (hn : P ≠ 0) : ∃ x, P x ≠ 0 := by
  by_contra! h
  exact hn (funext h)
theorem noZeroQ {q l : Form} (hq : q ∈ Q) (hl : l ∈ L) (hn : q ≠ 0) (hn' : l ≠ 0) :
    q*l ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := nzPoint hn
  obtain ⟨y,hy⟩ := nzPoint hn'
  have h (z) : q z = 0 ∨ l z = 0 := mul_eq_zero.mp (congrFun hz z)
  have he := (h x).resolve_left hx
  have h₁ := (h (x+y)).resolve_right (by rw [addL hl, he, zero_add]; exact hy)
  have h₂ := (h (x-y)).resolve_right (by rw [subL hl, he, zero_sub]; exact neg_ne_zero.mpr hy)
  exact hx (by linarith [paraQ hq x y, (h y).resolve_right hy])
theorem noZeroL {p l : Form} (hp : p ∈ L) (hl : l ∈ L) (hn : p ≠ 0) (hn' : l ≠ 0) :
    p*l ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := nzPoint hn
  obtain ⟨y,hy⟩ := nzPoint hn'
  have h (z) : p z = 0 ∨ l z = 0 := mul_eq_zero.mp (congrFun hz z)
  have he := (h x).resolve_left hx
  have h' := (h y).resolve_right hy
  have h₁ := (h (x+y)).resolve_right (by rw [addL hl, he, zero_add]; exact hy)
  rw [addL hp, h', add_zero] at h₁
  exact hx h₁
end CapCub101
end
end

/- CapVan101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000
variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}
def van (W : Space) (s : Finset Pt) : Space where
  carrier := {p | p ∈ W ∧ ∀ x ∈ s, p x = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨W.add_mem hf hg, fun x hx => by simp [hf' x hx,hg' x hx]⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨W.smul_mem c hf, fun x hx => by simp [hf' x hx]⟩
theorem van_le : van W s ≤ W := fun _ h => h.1
instance finiteVan [FiniteDimensional ℝ W] : FiniteDimensional ℝ (van W s) :=
  .of_injective _ (Submodule.inclusion_injective (van_le (W:=W) (s:=s)))
theorem van_anti (h : s ⊆ t) : van W t ≤ van W s := fun _ hh =>
  ⟨hh.1,fun _ hx => hh.2 _ (h hx)⟩
def eva (W : Space) (s : Finset Pt) : W →ₗ[ℝ] (s → ℝ) where
  toFun p x := p.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem nullity (W : Space) [FiniteDimensional ℝ W] (s : Finset Pt) :
    finrank ℝ W ≤ s.card + finrank ℝ (van W s) := by
  have h : (eva W s).ker.map W.subtype = van W s := by
    ext p
    constructor
    · rintro ⟨⟨q,hq⟩,hq',rfl⟩
      have he := LinearMap.mem_ker.mp hq'
      exact ⟨hq, fun x hx => congrFun he ⟨x,hx⟩⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨p,hp⟩, LinearMap.mem_ker.mpr (funext fun x => h x x.property), rfl⟩
  rw [←h, Submodule.finrank_map_subtype_eq, ← (eva W s).finrank_range_add_finrank_ker]
  apply Nat.add_le_add_right
  simpa [finrank_pi] using (eva W s).range.finrank_le
theorem through (W : Space) [FiniteDimensional ℝ W] (s : Finset Pt)
    (h : s.card < finrank ℝ W) : ∃ p ∈ van W s, p ≠ 0 := by
  by_contra! hp
  have hz : van W s = ⊥ := bot_unique fun p h => by simp [hp p h]
  have hv := nullity W s
  rw [hz,finrank_bot] at hv
  omega
def separates (W : Space) (s : Finset Pt) : Prop :=
  ∀ x ∈ s, ∃ p ∈ W, p x ≠ 0 ∧ ∀ y ∈ s, y ≠ x → p y = 0
theorem sep_sub (h : separates W s) (hsub : t ⊆ s) : separates W t := by
  intro x hx
  obtain ⟨p,hp,hn,he⟩ := h _ (hsub hx)
  exact ⟨p,hp,hn,fun _ hy => he _ (hsub hy)⟩
theorem sep_dim [FiniteDimensional ℝ W] (h : separates W s) :
    s.card + finrank ℝ (van W s) ≤ finrank ℝ W := by
  induction s using Finset.induction_on with
  | empty => simpa using (Submodule.finrank_mono (van_le (s:=∅) (W:=W)))
  | @insert x s hx ih =>
    have h' := ih (sep_sub h (Finset.subset_insert _ _))
    obtain ⟨p,hp,hn,he⟩ := h x (Finset.mem_insert_self _ _)
    have lt : van W (insert x s) < van W s := by
      refine lt_of_le_not_ge (van_anti (Finset.subset_insert _ _)) ?_
      intro H
      have hz : p ∈ van W s := ⟨hp,fun y hy => he _ (Finset.mem_insert_of_mem hy)
        (fun e => hx (e ▸ hy))⟩
      exact hn ((H hz).2 x (Finset.mem_insert_self _ _))
    have hf := Submodule.finrank_lt_finrank_of_lt lt
    rw [Finset.card_insert_of_notMem hx]
    omega
theorem dictated [FiniteDimensional ℝ W] (hW : finrank ℝ W ≤ 1)
    (hp : p ∈ W) (hn : p ≠ 0) (hq : q ∈ W) : ∃ c : ℝ, c • p = q := by
  have le : Submodule.span ℝ ({p} : Set Form) ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  have he := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_singleton hn]; exact hW)
  exact Submodule.mem_span_singleton.mp (he.symm ▸ hq)
def times (q : Form) (W : Space) : W →ₗ[ℝ] Form where
  toFun p := q * p.val
  map_add' p p' := mul_add q p.val p'.val
  map_smul' c p := by ext x; simp; ring
def mixed (q : Form) (W : Space) : Space := (times q W).range
instance finiteMix [FiniteDimensional ℝ W] : FiniteDimensional ℝ (mixed q W) :=
  Module.Finite.range _
theorem mem_mixed : p ∈ mixed q W ↔ ∃ g ∈ W, q * g = p := by
  constructor
  · rintro ⟨⟨g,hg⟩,he⟩
    exact ⟨g,hg,he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨⟨g,hg⟩,he⟩
theorem dim_mix (h : ∀ g ∈ W, g ≠ 0 → q * g ≠ 0) :
    finrank ℝ (mixed q W) = finrank ℝ W := by
  apply LinearMap.finrank_range_of_inj (f:=times q W)
  rw [←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨g,hg⟩ hz
  apply Subtype.ext
  exact by_contra fun hn => h g hg hn hz
theorem saturated {U V : Space} [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hu : U ≤ W) (hv : V ≤ W) (hn : U ⊓ V = ⊥)
    (hd : finrank ℝ W ≤ finrank ℝ U + finrank ℝ V) : W = U ⊔ V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hn,finrank_bot,add_zero] at h
  exact (Submodule.eq_of_le_of_finrank_le (sup_le hu hv) (h.symm ▸ hd)).symm
theorem minimal (W : Space) [FiniteDimensional ℝ W] (s : Finset Pt)
    (h : van W s = ⊥) : ∃ t ⊆ s, t.card = finrank ℝ W ∧ separates W t := by
  let P := s.powerset.filter fun t => van W t = ⊥
  have hs : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩
  obtain ⟨t,ht,hmin⟩ := P.exists_min_image Finset.card ⟨s,hs⟩
  obtain ⟨ht',hz⟩ := Finset.mem_filter.mp ht
  have hts := Finset.mem_powerset.mp ht'
  have hsep : separates W t := by
    intro x hx
    have hn : van W (t.erase x) ≠ ⊥ := by
      intro he
      have le := hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hts),he⟩)
      exact (Finset.card_erase_lt_of_mem hx).not_ge le
    obtain ⟨q,hq,hne⟩ := (Submodule.ne_bot_iff _).mp hn
    refine ⟨q,hq.1,?_,fun y hy hyx => hq.2 _ (Finset.mem_erase.mpr ⟨hyx,hy⟩)⟩
    intro he
    apply hne
    apply (Submodule.mem_bot ℝ).mp
    rw [←hz]
    refine ⟨hq.1,fun y hy => ?_⟩
    by_cases e : y = x
    · exact e ▸ he
    exact hq.2 _ (Finset.mem_erase.mpr ⟨e,hy⟩)
  refine ⟨t,hts,?_,hsep⟩
  have h1 := nullity W t
  have h2 := sep_dim hsep
  rw [hz,finrank_bot] at h1 h2
  omega
def Geo (s : Finset Pt) : Prop :=
  (∀ x ∈ s, ∃ l ∈ L, l x ≠ 0) ∧
  (∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∃ l ∈ L, l x ≠ 0 ∧ l y = 0)
def Few (W : Space) (s : Finset Pt) (n : ℕ) : Prop :=
  ∀ t ⊆ s, ∀ p ∈ van W t, p ≠ 0 → t.card ≤ n
theorem Geo.sub (h : Geo s) (hsub : t ⊆ s) : Geo t :=
  ⟨fun x hx => h.1 x (hsub hx),fun x hx y hy => h.2 x (hsub hx) y (hsub hy)⟩
theorem Few.sub {n : ℕ} (h : Few W s n) (hsub : t ⊆ s) : Few W t n :=
  fun _ hu => h _ (hu.trans hsub)
theorem Few.large {n : ℕ} (h : Few W s n) (hsub : t ⊆ s) (hc : n < t.card) :
    van W t = ⊥ := by
  by_contra hn
  obtain ⟨_,hp,hn'⟩ := (Submodule.ne_bot_iff _).mp hn
  exact hc.not_ge (h _ hsub _ hp hn')
theorem Few.avoid {n : ℕ} (h : Few W s n) (hp : p ∈ W) (hn : p ≠ 0) :
    s.card ≤ n + (s.filter fun x => p x ≠ 0).card := by
  have hh := h (s.filter fun x => p x = 0) (Finset.filter_subset _ _) p
    ⟨hp,fun _ hx => (Finset.mem_filter.mp hx).2⟩ hn
  exact (Finset.card_filter_add_card_filter_not (s:=s) (fun x => p x = 0)).symm.le.trans
    (Nat.add_le_add_right hh _)
theorem Few.product {m n : ℕ} (h : Few W s m) (h' : Few Z s n)
    (hp : p ∈ W) (hn : p ≠ 0) (hq : q ∈ Z) (hq' : q ≠ 0)
    (hz : ∀ x ∈ s, (p*q) x = 0) : s.card ≤ m + n := by
  apply (h.avoid hp hn).trans
  apply Nat.add_le_add_left
  refine h' _ (Finset.filter_subset _ _) q ⟨hq,?_⟩ hq'
  intro x hx
  obtain ⟨hx',hnx⟩ := Finset.mem_filter.mp hx
  exact (mul_eq_zero.mp (hz x hx')).resolve_left hnx
theorem two (h : Geo s) (hc : s.card = 2) : separates L s := by
  intro x hx
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp
    (show (s.erase x).card = 1 by rw [Finset.card_erase_of_mem hx,hc])
  have hbx := Finset.mem_erase.mp (show b ∈ s.erase x by simp [hb])
  obtain ⟨l,hl,hn,hz⟩ := h.2 _ hx _ hbx.2 hbx.1
  refine ⟨l,hl,hn,fun y hy hyx => ?_⟩
  have h' := Finset.mem_erase.mpr ⟨hyx,hy⟩
  rw [hb,Finset.mem_singleton] at h'
  exact h' ▸ hz
theorem three (h : Geo s) (hc : s.card = 3) : separates Q s := by
  intro x hx
  obtain ⟨b,c,_,hbc⟩ := Finset.card_eq_two.mp
    (show (s.erase x).card = 2 by rw [Finset.card_erase_of_mem hx,hc])
  have hbx := Finset.mem_erase.mp (show b ∈ s.erase x by simp [hbc])
  have hcx := Finset.mem_erase.mp (show c ∈ s.erase x by simp [hbc])
  obtain ⟨l,hl,hn,hz⟩ := h.2 _ hx _ hbx.2 hbx.1
  obtain ⟨l',hl',hn',hz'⟩ := h.2 _ hx _ hcx.2 hcx.1
  refine ⟨l*l',mulL hl hl',mul_ne_zero hn hn',fun y hy hyx => ?_⟩
  have h' := Finset.mem_erase.mpr ⟨hyx,hy⟩
  rw [hbc,Finset.mem_insert,Finset.mem_singleton] at h'
  rcases h' with rfl|rfl <;> simp [hz,hz']
theorem four (h : Geo s) (hc : s.card = 4) : separates C s := by
  intro x hx
  obtain ⟨b,hb⟩ := Finset.card_pos.mp
    (show 0 < (s.erase x).card by rw [Finset.card_erase_of_mem hx,hc]; decide)
  have hbx := Finset.mem_erase.mp hb
  obtain ⟨l,hl,hn,hz⟩ := h.2 _ hx _ hbx.2 hbx.1
  obtain ⟨p,hp,hp',he⟩ := three (h.sub (Finset.erase_subset b s))
    (by rw [Finset.card_erase_of_mem hbx.2,hc]) x (Finset.mem_erase.mpr ⟨hbx.1.symm,hx⟩)
  refine ⟨p*l,mulQ hp hl,mul_ne_zero hp' hn,fun y hy hyx => ?_⟩
  by_cases e : y = b
  · simp [e,hz]
  simp [he y (Finset.mem_erase.mpr ⟨e,hy⟩) hyx]
end CapCub101
end
end

/- CapDivide101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000
variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}
theorem lineThrough (x y : Pt) : ∃ l ∈ L, l ≠ 0 ∧ l x = 0 ∧ l y = 0 := by
  obtain ⟨l,hl,hn⟩ := through L {x,y} (by
    rw [dimL]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))
  exact ⟨l,hl.1,hn,hl.2 _ (by simp),hl.2 _ (by simp)⟩
theorem cutpair {n : ℕ} (few : Few L s 2) (h : s.card = n + 2) (hn : 0 < n)
    (hx : x ∈ s) :
    ∃ t ⊆ s, x ∈ t ∧ t.card = n ∧ ∃ l ∈ L, l x ≠ 0 ∧ ∀ y ∈ s, y ∉ t → l y = 0 := by
  obtain ⟨u,hu,hu'⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (s.erase x).card by rw [Finset.card_erase_of_mem hx,h]; omega)
  have hus : u ⊆ s := hu.trans (Finset.erase_subset _ _)
  have hxu : x ∉ u := fun hh => (Finset.mem_erase.mp (hu hh)).1 rfl
  obtain ⟨l,hl,hnl⟩ := through L u (by rw [hu',dimL]; decide)
  have hn' : l x ≠ 0 := by
    intro he
    have hcard := few (insert x u) (Finset.insert_subset hx hus) l
      ⟨hl.1,fun y hy => by
        rcases Finset.mem_insert.mp hy with hxy|hy'
        · exact hxy ▸ he
        exact hl.2 _ hy'⟩ hnl
    rw [Finset.card_insert_of_notMem hxu,hu'] at hcard
    omega
  refine ⟨s \ u, Finset.sdiff_subset,Finset.mem_sdiff.mpr ⟨hx,hxu⟩,?_,l,hl.1,hn',?_⟩
  · rw [Finset.card_sdiff_of_subset hus,hu',h]
    omega
  intro y hy hyu
  exact hl.2 y (by_contra fun hny => hyu (Finset.mem_sdiff.mpr ⟨hy,hny⟩))
theorem seven (few : Few L s 2) (hc : s.card = 7) : separates C s := by
  intro x hx
  obtain ⟨t,ht,hxt,nt,l₁,h₁,n₁,z₁⟩ := cutpair (n:=5) few hc (by decide) hx
  obtain ⟨u,hu,hxu,nu,l₂,h₂,n₂,z₂⟩ := cutpair (n:=3) (few.sub ht) nt (by decide) hxt
  obtain ⟨v,_,hxv,nv,l₃,h₃,n₃,z₃⟩ := cutpair (n:=1) ((few.sub ht).sub hu) nu (by decide) hxu
  refine ⟨l₁*l₂*l₃,mulQ (mulL h₁ h₂) h₃,mul_ne_zero (mul_ne_zero n₁ n₂) n₃,
    fun y hy hyx => ?_⟩
  by_cases ht' : y ∈ t
  · by_cases hu' : y ∈ u
    · have hny : y ∉ v := fun hyv =>
        hyx (Finset.card_le_one.mp nv.le _ hyv _ hxv)
      simp [z₃ _ hu' hny]
    simp [z₂ _ ht' hu']
  simp [z₁ _ hy ht']
theorem linethird (h : Geo s) (hc : s.card = 2)
    (hl : l ∈ van L s) (hn : l ≠ 0) (h0 : l x = 0)
    (hp : p ∈ van L s) : p x = 0 := by
  have hd := sep_dim (two h hc)
  rw [hc,dimL] at hd
  obtain ⟨c,rfl⟩ := dictated (by omega) hl hn hp
  simp [h0]
theorem divide [FiniteDimensional ℝ W] (Z : Space) {w : Form} (h : separates W s)
    (hd : finrank ℝ W ≤ s.card + finrank ℝ Z)
    (hz : ∀ x ∈ s, w x = 0)
    (ht : ∀ g ∈ Z, w * g ∈ W)
    (hn : ∀ g ∈ Z, g ≠ 0 → w * g ≠ 0)
    (hp : p ∈ van W s) : ∃ g ∈ Z, w * g = p := by
  have hs : mixed w Z ≤ van W s := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_mixed.mp hf
    exact ⟨ht _ hg,fun x hx => by simp [hz x hx]⟩
  have he := Submodule.eq_of_le_of_finrank_le hs (by
    rw [dim_mix hn]
    have := sep_dim h
    omega)
  exact mem_mixed.mp (he.symm ▸ hp)
theorem factorL (h : Geo s) (hc : s.card = 3) (hl : l ∈ van L s) (hn : l ≠ 0)
    (hp : p ∈ van Q s) : ∃ g ∈ L, l * g = p :=
  divide L (three h hc) (by rw [dimQ,dimL,hc]) hl.2
    (fun _ hg => mulL hl.1 hg) (fun _ hg => noZeroL hl.1 hg hn) hp
theorem factorQ (h : Geo s) (hc : s.card = 4) (hl : l ∈ van L s) (hn : l ≠ 0)
    (hp : p ∈ van C s) : ∃ g ∈ Q, l * g = p :=
  divide Q (four h hc) (by rw [dimQ,dimC,hc]) hl.2
    (fun _ hg => by rw [mul_comm]; exact mulQ hg hl.1)
    (fun _ hg hng => by rw [mul_comm]; exact noZeroQ hg hl.1 hng hn) hp
theorem factorC (h : Few L s 2) (hc : s.card = 7) (hq : q ∈ van Q s) (hn : q ≠ 0)
    (hp : p ∈ van C s) : ∃ g ∈ L, q * g = p :=
  divide L (seven h hc) (by rw [dimL,dimC,hc]) hq.2
    (fun _ hg => mulQ hq.1 hg) (fun _ hg => noZeroQ hq.1 hg hn) hp
theorem fewQ (h : Geo s) (fourMax : Few L s 4)
    (hc : p ∈ van C s)
    (hdeg : ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p) : Few Q s 8 := by
  intro t ht q hq nq
  by_contra! big
  have few : Few L t 2 := by
    intro u hu l hl nl
    by_contra! tooMany
    obtain ⟨v,hv,cv⟩ := Finset.exists_subset_card_eq (show 3 ≤ u.card from tooMany)
    have hvt := hv.trans hu
    obtain ⟨g,hg,rfl⟩ := factorL (h.sub (hvt.trans ht)) cv (van_anti hv hl) nl
      (van_anti hvt hq)
    have ng : g ≠ 0 := fun e => nq (by rw [e,mul_zero])
    exact big.not_ge ((fourMax.sub ht).product (fourMax.sub ht) hl.1 nl hg ng hq.2)
  obtain ⟨u,hu,cu⟩ := Finset.exists_subset_card_eq (show 7 ≤ t.card by omega)
  obtain ⟨g,hg,he⟩ := factorC (few.sub hu) cu (van_anti hu hq) nq
    (van_anti (hu.trans ht) hc)
  exact hdeg ⟨q,hq.1,g,hg,he⟩
end CapCub101
end
end

/- CapChasles101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000
variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}
variable {a b c d e f g i j : Pt}
def full (p : Form) (a b c : Pt) := p a = 0 ∧ p b = 0 ∧ p c = 0
def duo (p : Form) (a b c : Pt) :=
  (p a = 0 ∧ p b = 0) ∨ (p a = 0 ∧ p c = 0) ∨ (p b = 0 ∧ p c = 0)
structure Row (s : Finset Pt) (a b c : Pt) where
  l : Form
  d : Pt
  hl : l ∈ L
  nl : l ≠ 0
  h₁ : a ∈ s
  h₂ : b ∈ s
  h₃ : c ∈ s
  h₄ : d ∈ s
  xy : a ≠ b
  xz : a ≠ c
  yz : b ≠ c
  xd : a ≠ d
  yd : b ≠ d
  zd : c ≠ d
  hₐ : l a = 0
  hᵦ : l b = 0
  h𝒸 : l c = 0
  hd : l d = 0
def off (l : Form) (a b c : Pt) := l a ≠ 0 ∧ l b ≠ 0 ∧ l c ≠ 0
theorem duo.grow (h : Geo s) (r : Row s a b c) (hl : l ∈ L)
    (hz : duo l a b c) : full l a b c := by
  have aux {u v w : Pt} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v)
      (h₁ : r.l u = 0) (h₂ : r.l v = 0) (h₃ : r.l w = 0)
      (he : l u = 0 ∧ l v = 0) : l w = 0 := by
    exact linethird (h.sub (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
      (Finset.card_eq_two.mpr ⟨u,v,hne,rfl⟩)
      ⟨r.hl,by simp [h₁,h₂]⟩ r.nl h₃ ⟨hl,by simp [he]⟩
  rcases hz with hab|hac|hbc
  · exact ⟨hab.1,hab.2,aux r.h₁ r.h₂ r.xy r.hₐ r.hᵦ r.h𝒸 hab⟩
  · exact ⟨hac.1,aux r.h₁ r.h₃ r.xz r.hₐ r.h𝒸 r.hᵦ hac,hac.2⟩
  · exact ⟨aux r.h₂ r.h₃ r.yz r.hᵦ r.h𝒸 r.hₐ hbc,hbc.1,hbc.2⟩
theorem Row.spare (r : Row s a b c) (h : Geo s) (hl : l ∈ L)
    (hy : l a = 0 ∨ l b = 0 ∨ l c = 0) (hn : ¬full l a b c) : l r.d ≠ 0 := by
  intro hz
  apply hn
  have aux {u : Pt} (hu : u ∈ s) (hne : u ≠ r.d) (h₁ : r.l u = 0)
      (he : l u = 0) : full l a b c := by
    have h' {w} (hw : r.l w = 0) : l w = 0 :=
      linethird (h.sub (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr r.h₄)))
        (Finset.card_eq_two.mpr ⟨u,r.d,hne,rfl⟩)
        ⟨r.hl,by simp [h₁,r.hd]⟩ r.nl hw ⟨hl,by simp [he,hz]⟩
    exact ⟨h' r.hₐ,h' r.hᵦ,h' r.h𝒸⟩
  rcases hy with h₁|h₁|h₁
  · exact aux r.h₁ r.xd r.hₐ h₁
  · exact aux r.h₂ r.yd r.hᵦ h₁
  exact aux r.h₃ r.zd r.h𝒸 h₁
theorem Row.factorQ (r : Row s a b c) (h : Geo s) (hp : p ∈ Q) (hz : full p a b c) :
    ∃ l ∈ L, r.l * l = p := by
  exact factorL (h.sub (Finset.insert_subset r.h₁
    (Finset.insert_subset r.h₂ (Finset.singleton_subset_iff.mpr r.h₃))))
    (Finset.card_eq_three.mpr ⟨a,b,c,r.xy,r.xz,r.yz,rfl⟩)
    ⟨r.hl,by simp [r.hₐ,r.hᵦ,r.h𝒸]⟩ r.nl ⟨hp,by simp [hz.1,hz.2.1,hz.2.2]⟩
theorem Row.factorC (r : Row s a b c) (h : Geo s) (hp : p ∈ C)
    (hz : full p a b c) (hd : p r.d = 0) : ∃ q ∈ Q, r.l * q = p := by
  have hsub : {a,b,c,r.d} ⊆ s := Finset.insert_subset r.h₁
    (Finset.insert_subset r.h₂ (Finset.insert_subset r.h₃ (Finset.singleton_subset_iff.mpr r.h₄)))
  have card : ({a,b,c,r.d} : Finset Pt).card = 4 := by
    simp [r.xy,r.xz,r.yz,r.xd,r.yd,r.zd]
  exact CapCub101.factorQ (h.sub hsub) card
    ⟨r.hl,by simp [r.hₐ,r.hᵦ,r.h𝒸,r.hd]⟩ r.nl ⟨hp,by simp [hz.1,hz.2.1,hz.2.2,hd]⟩
theorem full.combo (hp : full p a b c) (hq : full q a b c) (v : ℝ) :
    full (p-v • q) a b c := by
  simp [full,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]
theorem full.cancel (hp : full (l*p) a b c) (ho : off l a b c) : full p a b c :=
  ⟨(mul_eq_zero.mp hp.1).resolve_left ho.1,
   (mul_eq_zero.mp hp.2.1).resolve_left ho.2.1,
   (mul_eq_zero.mp hp.2.2).resolve_left ho.2.2⟩
theorem duo.combo (hp : duo p a b c) (hq : full q a b c) (v : ℝ) :
    duo (p-v • q) a b c := by
  simp [duo,hq.1,hq.2.1,hq.2.2]
  exact hp
theorem duo.cancel (hp : duo (l*p) a b c) (ho : off l a b c) : duo p a b c := by
  simpa [duo,ho.1,ho.2.1,ho.2.2] using hp
theorem chasles (h : Geo s) (r : Row s a b c) (u : Row s d e f) (v : Row s g i j)
    (hu : off r.l d e f) (hv : off r.l g i j) (huv : off u.l g i j)
    (hp : p ∈ C) (hq : q ∈ C) (hst : q r.d ≠ 0)
    (qr : full q a b c) (qu : full q d e f) (qv : full q g i j)
    (pr : full p a b c) (pu : full p d e f) (pv : duo p g i j) : full p g i j := by
  let α := p r.d / q r.d
  have h0 : (p-α • q) r.d = 0 := by
    simp [α,div_mul_cancel₀ _ hst]
  obtain ⟨w,hw,he⟩ := r.factorC h (C.sub_mem hp (C.smul_mem α hq)) (pr.combo qr α) h0
  have hw' := pu.combo qu α
  have hv' := pv.combo qv α
  rw [←he] at hw' hv'
  obtain ⟨l,hl,hl'⟩ := u.factorQ h hw (hw'.cancel hu)
  have hv'' := hv'.cancel hv
  rw [←hl'] at hv''
  have hlast := (hv''.cancel huv).grow h v hl
  have hfinal : full (p-α • q) g i j := by
    rw [←he,←hl']
    simp [full,hlast.1,hlast.2.1,hlast.2.2]
  simpa [full,qv.1,qv.2.1,qv.2.2] using hfinal
end CapCub101
end
end

/- CapWeave101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000
variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}
variable {a b c d e f g i j : Pt}
def eight (p : Form) (a b c d e f g i j : Pt) : Prop :=
  (duo p a b c ∧ full p d e f ∧ full p g i j) ∨
  (full p a b c ∧ duo p d e f ∧ full p g i j) ∨
  (full p a b c ∧ full p d e f ∧ duo p g i j)
def nine (p : Form) (a b c d e f g i j : Pt) : Prop :=
  full p a b c ∧ full p d e f ∧ full p g i j
theorem weave (h : Geo s) (r : Row s a b c) (u : Row s d e f) (v : Row s g i j)
    (x : Row s a e j) (y : Row s d i c) (z : Row s g b f)
    (ru : off r.l d e f) (rv : off r.l g i j) (ur : off u.l a b c)
    (uv : off u.l g i j) (vr : off v.l a b c) (vu : off v.l d e f)
    (xb : x.l b ≠ 0) (xd : x.l d ≠ 0)
    (ya : y.l a ≠ 0) (ye : y.l e ≠ 0)
    (za : z.l a ≠ 0) (zd : z.l d ≠ 0)
    (hp : p ∈ C) (he : eight p a b c d e f g i j) : nine p a b c d e f g i j := by
  let q := x.l * y.l * z.l
  have hq : q ∈ C := mulQ (mulL x.hl y.hl) z.hl
  have qr : full q a b c := by simp [full,q,x.hₐ,y.h𝒸,z.hᵦ]
  have qu : full q d e f := by simp [full,q,x.hᵦ,y.hₐ,z.h𝒸]
  have qv : full q g i j := by simp [full,q,x.h𝒸,y.hᵦ,z.hₐ]
  have hd : q r.d ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (r.spare h x.hl (.inl x.hₐ) (fun t => xb t.2.1))
      (r.spare h y.hl (.inr (.inr y.h𝒸)) (fun t => ya t.1)))
      (r.spare h z.hl (.inr (.inl z.hᵦ)) (fun t => za t.1))
  have hd' : q u.d ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (u.spare h x.hl (.inr (.inl x.hᵦ)) (fun t => xd t.1))
      (u.spare h y.hl (.inl y.hₐ) (fun t => ye t.2.1)))
      (u.spare h z.hl (.inr (.inr z.h𝒸)) (fun t => zd t.1))
  rcases he with ⟨pr,pu,pv⟩|⟨pr,pu,pv⟩|⟨pr,pu,pv⟩
  · exact ⟨chasles h u v r uv ur vr hp hq hd' qu qv qr pu pv pr,pu,pv⟩
  · exact ⟨pr,chasles h r v u rv ru vu hp hq hd qr qv qu pr pv pu,pv⟩
  exact ⟨pr,pu,chasles h r u v ru rv uv hp hq hd qr qu qv pr pu pv⟩
structure Tile (s : Finset Pt) (X Y T : ℕ → Pt) (a b c : ℕ)
    extends Row s (X a) (Y b) (T c) where
  nx : ∀ u < 40, u ≠ a → l (X u) ≠ 0
  ny : ∀ u < 40, u ≠ b → l (Y u) ≠ 0
  nt : ∀ u, 1 ≤ u → u ≤ 40 → u ≠ c → l (T u) ≠ 0
structure Patch (s : Finset Pt) (X Y T : ℕ → Pt) : Prop where
  geo : Geo s
  few : Few L s 4
  ix : Set.InjOn X {u | u < 40}
  iy : Set.InjOn Y {u | u < 40}
  it : Set.InjOn T {u | 1 ≤ u ∧ u ≤ 40}
  cell : ∀ a b c : ℕ, a < 40 → b < 40 → 1 ≤ c → c ≤ 40 → a+b = c →
    Nonempty (Tile s X Y T a b c)
variable {X Y T : ℕ → Pt}
theorem Tile.away {a b c : ℕ} (r : Tile s X Y T a b c) {u v w : ℕ}
    (hu : u < 40) (hv : v < 40) (hw : 1 ≤ w) (hw' : w ≤ 40)
    (ha : u ≠ a) (hb : v ≠ b) (hc : w ≠ c) : off r.l (X u) (Y v) (T w) :=
  ⟨r.nx _ hu ha,r.ny _ hv hb,r.nt _ hw hw' hc⟩
theorem Patch.step (h : Patch s X Y T) (hp : p ∈ C)
    (u v w : ℕ) (hw : u+v = w) (hw' : w+3 ≤ 40)
    (he : eight p (X u) (Y (v+1)) (T (w+1))
        (X (u+1)) (Y (v+2)) (T (w+3))
        (X (u+2)) (Y v) (T (w+2))) :
    nine p (X u) (Y (v+1)) (T (w+1))
        (X (u+1)) (Y (v+2)) (T (w+3))
        (X (u+2)) (Y v) (T (w+2)) := by
  obtain ⟨r⟩ := h.cell u (v+1) (w+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u'⟩ := h.cell (u+1) (v+2) (w+3) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v'⟩ := h.cell (u+2) v (w+2) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x⟩ := h.cell u (v+2) (w+2) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨y⟩ := h.cell (u+1) v (w+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨z⟩ := h.cell (u+2) (v+1) (w+3) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply weave h.geo r.toRow u'.toRow v'.toRow x.toRow y.toRow z.toRow _ _ _ _ _ _ _ _ _ _ _ _ hp he
  · apply r.away <;> omega
  · apply r.away <;> omega
  · apply u'.away <;> omega
  · apply u'.away <;> omega
  · apply v'.away <;> omega
  · apply v'.away <;> omega
  · apply x.ny <;> omega
  · apply x.nx <;> omega
  · apply y.nx <;> omega
  · apply y.ny <;> omega
  · apply z.nx <;> omega
  · apply z.nx <;> omega
def Grown (p : Form) (X Y T : ℕ → Pt) (n : ℕ) : Prop :=
  (∀ u < n, p (X u) = 0) ∧ (∀ u < n, p (Y u) = 0) ∧ (∀ u, 1 ≤ u → u ≤ n → p (T u) = 0)
theorem Patch.next (h : Patch s X Y T) (hp : p ∈ C) (h3 : p (X 3) = 0)
    {m : ℕ} (hm : m+4 ≤ 40) (old : Grown p X Y T (m+3)) : Grown p X Y T (m+4) := by
  obtain ⟨hx,hy,ht⟩ := old
  have ht' : p (T (m+4)) = 0 := by
    have he := h.step hp 1 m (m+1) (by omega) hm
      (.inr (.inl ⟨⟨hx 1 (by omega),hy _ (by omega),ht _ (by omega) (by omega)⟩,
        .inl ⟨hx 2 (by omega),hy _ (by omega)⟩,h3,hy _ (by omega),ht _ (by omega) (by omega)⟩))
    exact he.2.1.2.2
  have hy' : p (Y (m+3)) = 0 := by
    have he := h.step hp 0 (m+1) (m+1) (by omega) hm
      (.inr (.inl ⟨⟨hx 0 (by omega),hy _ (by omega),ht _ (by omega) (by omega)⟩,
        .inr (.inl ⟨hx 1 (by omega),ht'⟩),
        hx 2 (by omega),hy _ (by omega),ht _ (by omega) (by omega)⟩))
    exact he.2.1.2.1
  have hx' : p (X (m+3)) = 0 := by
    have he := h.step hp (m+1) 0 (m+1) (by omega) hm
      (.inr (.inr ⟨⟨hx _ (by omega),hy 1 (by omega),ht _ (by omega) (by omega)⟩,
        ⟨hx _ (by omega),hy 2 (by omega),ht'⟩,
        .inr (.inr ⟨hy 0 (by omega),ht _ (by omega) (by omega)⟩)⟩))
    exact he.2.2.1
  refine ⟨fun u hu => ?_,fun u hu => ?_,fun u hu hu' => ?_⟩
  · by_cases e : u = m+3
    · exact e ▸ hx'
    exact hx _ (by omega)
  · by_cases e : u = m+3
    · exact e ▸ hy'
    exact hy _ (by omega)
  by_cases e : u = m+4
  · exact e ▸ ht'
  exact ht _ hu (by omega)
theorem Patch.through (h : Patch s X Y T) : ∃ p ∈ C, p ≠ 0 ∧ Grown p X Y T 40 := by
  let t : Finset Pt := {X 0,X 1,X 2,X 3,Y 0,Y 1,Y 2,T 2,T 3}
  have hc : t.card < finrank ℝ C := by
    rw [dimC]
    dsimp only [t]
    repeat' apply lt_of_le_of_lt (Finset.card_insert_le _ _) <;> apply Nat.succ_lt_succ
    simp
  obtain ⟨p,hp,np⟩ := CapCub101.through C t hc
  have h3 : p (X 3) = 0 := hp.2 _ (by simp [t])
  have h1 : p (T 1) = 0 := by
    have he := h.step hp.1 0 0 0 rfl (by decide)
      (.inl ⟨.inl ⟨hp.2 _ (by simp [t]),hp.2 _ (by simp [t])⟩,
        ⟨hp.2 _ (by simp [t]),hp.2 _ (by simp [t]),hp.2 _ (by simp [t])⟩,
        hp.2 _ (by simp [t]),hp.2 _ (by simp [t]),hp.2 _ (by simp [t])⟩)
    exact he.1.2.2
  have start : Grown p X Y T 3 := by
    refine ⟨fun u hu => ?_,fun u hu => ?_,fun u hu hu' => ?_⟩
    · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl <;>
        apply hp.2 <;> simp [t]
    · rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl <;>
        apply hp.2 <;> simp [t]
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl
    · exact h1
    · exact hp.2 _ (by simp [t])
    exact hp.2 _ (by simp [t])
  have all (m : ℕ) (hm : m+3 ≤ 40) : Grown p X Y T (m+3) := by
    induction m with
    | zero => exact start
    | succ n ih => exact h.next hp.1 h3 hm (ih (by omega))
  exact ⟨p,hp.1,np,all 37 le_rfl⟩
end CapCub101
end
end

/- CapUnique101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000
variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}
theorem van_sep (h : Geo s) (hs : separates Q s) : separates C s := by
  intro x hx
  obtain ⟨p,hp,hn,he⟩ := hs _ hx
  obtain ⟨l,hl,hn'⟩ := h.1 _ hx
  exact ⟨p*l,mulQ hp hl,mul_ne_zero hn hn',fun y hy hyx => by simp [he y hy hyx]⟩
theorem spread (h : Geo s) (few : Few L s 4) (fq : Few Q s 8) (hs : 16 < s.card)
    (ht : t ⊆ s) (ht' : t.card = 6) (ht'' : separates Q t)
    (hbig : 2 ≤ finrank ℝ (van C s))
    (hp : p ∈ Q) (hpx : p x ≠ 0) (hpz : ∀ z ∈ t, z ≠ x → p z = 0)
    (hq : q ∈ Q) (hqz : ∀ z ∈ t, z ≠ y → q z = 0)
    (hl : l ∈ L) (hly : l y = 0) :
    ∃ g ∈ L, g x = 0 ∧ ∀ z ∈ s, q z * l z = p z * g z := by
  let U := mixed p (van L {x})
  have hn : p ≠ 0 := fun he => hpx (by rw [he]; rfl)
  have hu : U ≤ van C t := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_mixed.mp hf
    refine ⟨mulQ hp hg.1,fun z hz => ?_⟩
    by_cases e : z = x
    · simp [e,hg.2 x (by simp)]
    simp [hpz z hz e]
  have hr : U ⊓ van C s = ⊥ := by
    by_contra hr'
    obtain ⟨f,⟨hf,hf'⟩,hnf⟩ := (Submodule.ne_bot_iff _).mp hr'
    obtain ⟨g,hg,rfl⟩ := mem_mixed.mp hf
    have ng : g ≠ 0 := fun he => hnf (by rw [he,mul_zero])
    have := fq.product few hp hn hg.1 ng hf'.2
    omega
  have hd : 2 ≤ finrank ℝ U := by
    have hd' := nullity L {x}
    rw [dimL,Finset.card_singleton] at hd'
    dsimp [U]
    rw [dim_mix (fun g (hg : g ∈ van L {x}) => noZeroQ hp hg.1 hn)]
    omega
  have hw := sep_dim (van_sep (h.sub ht) ht'')
  rw [ht',dimC] at hw
  have he := saturated hu (van_anti (W:=C) ht) hr (by omega)
  have hq' : q*l ∈ van C t := by
    refine ⟨mulQ hq hl,fun z hz => ?_⟩
    by_cases e : z = y
    · simp [e,hly]
    simp [hqz z hz e]
  rw [he] at hq'
  obtain ⟨g,hg,f,hf,hgf⟩ := Submodule.mem_sup.mp hq'
  obtain ⟨w,hw',rfl⟩ := mem_mixed.mp hg
  refine ⟨w,hw'.1,hw'.2 _ (by simp),fun z hz => ?_⟩
  have hsum := congrFun hgf z
  simpa [hf.2 z hz] using hsum.symm
theorem unique (h : Geo s) (few : Few L s 4) (fq : Few Q s 8) (hs : 16 < s.card) :
    finrank ℝ (van C s) ≤ 1 := by
  by_contra! bad
  obtain ⟨t,ht,nt,sep⟩ := minimal Q s (fq.large (Finset.Subset.refl _) (by omega))
  rw [dimQ] at nt
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  obtain ⟨p,hp,hpx,hpz⟩ := sep x hx
  obtain ⟨q,hq,hqy,hqz⟩ := sep y hy
  obtain ⟨l,hl,hlx,hly⟩ := h.2 _ (ht hx) _ (ht hy) hxy.symm
  obtain ⟨m,hm,nm,hmx,hmy⟩ := lineThrough x y
  obtain ⟨u,hu,hux,hu'⟩ := spread h few fq hs ht nt sep bad hp hpx hpz hq hqz hl hly
  obtain ⟨v,hv,hvx,hv'⟩ := spread h few fq hs ht nt sep bad hp hpx hpz hq hqz hm hmy
  have np : p ≠ 0 := fun he => hpx (by rw [he]; rfl)
  have nq : q ≠ 0 := fun he => hqy (by rw [he]; rfl)
  have hprod : l*v-m*u = 0 := by
    have hps := fq.avoid hp np
    have hh : l*v-m*u ∈ van Q (s.filter fun z => p z ≠ 0) := by
      refine ⟨Q.sub_mem (mulL hl hv) (mulL hm hu),fun z hz => ?_⟩
      obtain ⟨hz',nz⟩ := Finset.mem_filter.mp hz
      simp only [Pi.sub_apply,Pi.mul_apply]
      apply (mul_eq_zero.mp ?_).resolve_left nz
      calc
        p z * (l z * v z - m z * u z) = l z * (p z * v z) - m z * (p z * u z) := by ring
        _ = 0 := by rw [←hv' _ hz',←hu' _ hz']; ring
    rw [fq.large (Finset.filter_subset _ _) (by omega)] at hh
    exact (Submodule.mem_bot ℝ).mp hh
  have vm : v = 0 := by
    ext z
    have a := congrFun hprod z
    have b := congrFun hprod (z+x)
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.zero_apply,addL hl,addL hv,addL hm,addL hu,
      hvx,hmx,hux,add_zero] at a b
    exact (mul_eq_zero.mp (show l x * v z = 0 by linarith)).resolve_left hlx
  have htiny := fq.product few hq nq hm nm (fun z hz => by simpa [vm] using hv' _ hz)
  omega
theorem uniqueThrough (h : Geo s) (few : Few L s 4) (hs : 16 < s.card)
    (hp : p ∈ van C s) (np : p ≠ 0) (nd : ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p)
    (hq : q ∈ van C s) : ∃ c : ℝ, c • p = q :=
  dictated (unique h few (fewQ h few hp nd) hs) hp np hq
end CapCub101
end
end

/- CapRecover101 -/
section
noncomputable section
namespace CapCub101
open Classical Module
set_option maxHeartbeats 900000
variable {W Z : Space} {s t : Finset Pt} {p q l : Form} {x y : Pt}
variable {X Y T : ℕ → Pt}
theorem omitFew (few : Few L s 4) (hl : l ∈ L) (nl : l ≠ 0)
    {U : ℕ → Pt} {b : Finset ℕ} (hin : ∀ i ∈ b, U i ∈ s)
    (inj : Set.InjOn U ↑b) : b.card ≤ 4 + (b.filter fun i => l (U i) ≠ 0).card := by
  let F := b.filter fun i => l (U i) = 0
  have hF := Finset.filter_subset (fun i => l (U i) = 0) b
  have hsub : F.image U ⊆ s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hin _ (hF hi)
  have he : l ∈ van L (F.image U) := by
    refine ⟨hl,fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  have hf := few _ hsub l he nl
  rw [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr hF))] at hf
  exact (Finset.card_filter_add_card_filter_not (s:=b) (fun i => l (U i) = 0)).symm.le.trans
    (Nat.add_le_add_right hf _)
theorem Patch.xin (h : Patch s X Y T) (i : ℕ) (hi : i < 40) : X i ∈ s := by
  obtain ⟨r⟩ := h.cell i 1 (i+1) hi (by decide) (by omega) (by omega) rfl
  exact r.h₁
theorem Patch.yin (h : Patch s X Y T) (j : ℕ) (hj : j < 40) : Y j ∈ s := by
  obtain ⟨r⟩ := h.cell 1 j (j+1) (by decide) hj (by omega) (by omega) (by omega)
  exact r.h₂
theorem Patch.tin (h : Patch s X Y T) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 40) : T j ∈ s := by
  obtain ⟨r⟩ := h.cell 1 (j-1) j (by decide) (by omega) hj hj' (by omega)
  exact r.h₃
theorem Patch.pick (h : Patch s X Y T) (hl : l ∈ L) (nl : l ≠ 0) :
    ∃ i < 5, l (X i) ≠ 0 ∧ ∃ b : Finset ℕ, b.card = 3 ∧
      ∀ j ∈ b, 1 ≤ j ∧ j ≤ 12 ∧ l (Y j) ≠ 0 ∧ l (T (i+j)) ≠ 0 := by
  have h5 (i) (hi : i ∈ Finset.range 5) : i < 40 := (Finset.mem_range.mp hi).trans (by decide)
  have hx := omitFew h.few hl nl (fun _ hi => h.xin _ (h5 _ hi)) (h.ix.mono (fun _ => h5 _))
  rw [Finset.card_range] at hx
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero
    (show ((Finset.range 5).filter fun i => l (X i) ≠ 0).card ≠ 0 by omega))
  obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
  have lt := Finset.mem_range.mp hi'
  let b := (Finset.range 13).erase 0
  have bsize : b.card = 12 := by
    unfold b
    rw [Finset.card_erase_of_mem (by simp),Finset.card_range]
  have hb (j) (hj : j ∈ b) : 1 ≤ j ∧ j ≤ 12 := by
    obtain ⟨h0,h1⟩ := Finset.mem_erase.mp hj
    have := Finset.mem_range.mp h1
    omega
  have hy := omitFew h.few hl nl (b:=b) (U:=Y) (fun j hj => h.yin j (by have := hb j hj; omega))
    (h.iy.mono (fun j hj => show j < 40 by have := hb j hj; omega))
  let c := b.filter fun j => l (Y j) ≠ 0
  have hc (j) (hj : j ∈ c) : 1 ≤ i+j ∧ i+j ≤ 40 := by
    have := hb _ (Finset.mem_filter.mp hj).1
    omega
  have ht := omitFew h.few hl nl (b:=c) (U:=fun j => T (i+j))
    (fun j hj => h.tin _ (hc j hj).1 (hc j hj).2)
    (fun _ hu _ hv e => Nat.add_left_cancel (h.it (hc _ hu) (hc _ hv) e))
  change b.card ≤ 4 + c.card at hy
  obtain ⟨u,hu,nu⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (c.filter fun j => l (T (i+j)) ≠ 0).card by omega)
  refine ⟨i,lt,hi'',u,nu,fun j hj => ?_⟩
  obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp (hu hj)
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj'
  exact ⟨(hb j hj₁).1,(hb j hj₁).2,hj₂,hj''⟩
theorem Row.contains {a b c z : Pt} (r : Row s a b c) (h : Geo s)
    (hl : l ∈ L) (nl : l ≠ 0) (hr : full l a b c) (hz : l z = 0) : r.l z = 0 := by
  exact linethird (h.sub (Finset.insert_subset r.h₁ (Finset.singleton_subset_iff.mpr r.h₂)))
    (Finset.card_eq_two.mpr ⟨a,b,r.xy,rfl⟩)
    ⟨hl,by simp [hr.1,hr.2.1]⟩ nl hz ⟨r.hl,by simp [r.hₐ,r.hᵦ]⟩
theorem Patch.clean (h : Patch s X Y T) (hp : Grown p X Y T 40) (np : p ≠ 0) :
    ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p := by
  rintro ⟨q,hq,l,hl,rfl⟩
  have nl : l ≠ 0 := fun e => np (by rw [e,mul_zero])
  have nq : q ≠ 0 := fun e => np (by rw [e,zero_mul])
  obtain ⟨i,hi,nx,b,nb,hb⟩ := h.pick hl nl
  have get (j) (hj : j ∈ b) : Nonempty (Tile s X Y T i j (i+j)) ∧
      full q (X i) (Y j) (T (i+j)) := by
    obtain ⟨hj1,hj2,ny,nt⟩ := hb j hj
    refine ⟨h.cell i j _ (by omega) (by omega) (by omega) (by omega) rfl,
      (mul_eq_zero.mp (hp.1 i (by omega))).resolve_right nx,
      (mul_eq_zero.mp (hp.2.1 j (by omega))).resolve_right ny,
      (mul_eq_zero.mp (hp.2.2 _ (by omega) (by omega))).resolve_right nt⟩
  obtain ⟨a,c,d,hac,had,hcd,eq⟩ := Finset.card_eq_three.mp nb
  have ha : a ∈ b := by simp [eq]
  have hc : c ∈ b := by simp [eq]
  have hd : d ∈ b := by simp [eq]
  obtain ⟨⟨r⟩,hr⟩ := get a ha
  obtain ⟨g,hg,he⟩ := r.toRow.factorQ h.geo hq hr
  have ng : g ≠ 0 := fun e => nq (by rw [←he,e,mul_zero])
  have second (j) (hj : j ∈ b) (jne : a ≠ j) :
      ∃ u : Tile s X Y T i j (i+j), full g (X i) (Y j) (T (i+j)) ∧ u.l ≠ 0 := by
    obtain ⟨⟨u⟩,hu⟩ := get j hj
    obtain ⟨hj1,hj2,_⟩ := hb _ hj
    rw [←he] at hu
    have gy := (mul_eq_zero.mp hu.2.1).resolve_left (r.ny j (by omega) jne.symm)
    have gt := (mul_eq_zero.mp hu.2.2).resolve_left
      (r.nt (i+j) (by omega) (by omega) (by omega))
    exact ⟨u,duo.grow h.geo u.toRow hg (.inr (.inr ⟨gy,gt⟩)),u.nl⟩
  obtain ⟨u,hu,_⟩ := second c hc hac
  obtain ⟨_,hv,_⟩ := second d hd had
  have dd := hb _ hd
  exact u.ny d (by omega) hcd.symm (u.toRow.contains h.geo hg ng hu hv.2.1)
theorem axis {Z : ℕ → Pt} (h : Geo s) (few : Few L s 4)
    (hz : ∀ u < 40, Z u ∈ s) (inj : Set.InjOn Z {u | u < 40})
    (hp : p ∈ C) (np : p ≠ 0) (hnd : ¬∃ q ∈ Q, ∃ l ∈ L, q * l = p)
    (hpz : ∀ u < 40, p (Z u) = 0) (hq : q ∈ C) (hqz : ∀ u < 40, q (Z u) = 0) :
    ∃ c : ℝ, c • p = q := by
  let z := (Finset.range 40).image Z
  have hsub : z ⊆ s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hz _ (Finset.mem_range.mp hi)
  have hc : z.card = 40 := by
    rw [show z = _ from rfl, Finset.card_image_of_injOn (inj.mono (fun _ => Finset.mem_range.mp)),
      Finset.card_range]
  apply uniqueThrough (h.sub hsub) (few.sub hsub) (by omega) ⟨hp,?_⟩ np hnd ⟨hq,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hpz _ (Finset.mem_range.mp hi)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hqz _ (Finset.mem_range.mp hi)
theorem Patch.recover (h : Patch s X Y T) (hp : p ∈ C) (np : p ≠ 0)
    (hg : Grown p X Y T 40) (hq : q ∈ C)
    (hside : (∀ u < 40, q (X u) = 0) ∨ (∀ u < 40, q (Y u) = 0)) :
    ∃ c : ℝ, c • p = q := by
  rcases hside with hx|hy
  · exact axis h.geo h.few h.xin h.ix hp np (h.clean hg np) hg.1 hq hx
  exact axis h.geo h.few h.yin h.iy hp np (h.clean hg np) hg.2.1 hq hy
end CapCub101
end
end

/- CapOnAxes101 -/
section
noncomputable section
namespace CapCub101
open Classical CapNet101 CapHJGrid101
set_option maxHeartbeats 1200000
variable {E : Type} {M : Finset E} {n : ℕ} {a b c : E → Pt} {s : Finset Pt}
structure Display (s : Finset Pt) (M : Finset E) (a b c : E → Pt) : Prop where
  geo : Geo s
  few : Few L s 4
  line : ∀ e ∈ M, ∃ r : Row s (a e) (b e) (c e),
    ∀ f ∈ M, (r.l (a f) = 0 → a f = a e) ∧
      (r.l (b f) = 0 → b f = b e) ∧ (r.l (c f) = 0 → c f = c e)
variable (P : Patches M a b c 40 n) (g : Torus n)
def node (P : Patches M a b c 40 n) (g : Torus n) (i j : ℕ) : E :=
  P.edge (spot g P.k i j)
def ax (P : Patches M a b c 40 n) (g : Torus n) (i : ℕ) : Pt := a (node P g i 0)
def byy (P : Patches M a b c 40 n) (g : Torus n) (i : ℕ) : Pt := b (node P g 0 i)
def diagC (P : Patches M a b c 40 n) (g : Torus n) (i : ℕ) : Pt := c (node P g (i-1) 1)
theorem node_in (hg : g ∈ P.anchors) (i j : ℕ) (hi : i < 40) (hj : j < 40) :
    spot g P.k i j ∈ P.nodes := P.valid g hg ⟨i,hi⟩ ⟨j,hj⟩
theorem x_same {g' : Torus n} (hg : g ∈ P.anchors) (hg' : g' ∈ P.anchors)
    (he : g.1 = g'.1) (i : ℕ) (hi : i < 40) : ax P g i = ax P g' i := by
  exact (P.ra _ (node_in P g hg _ _ hi (by decide : 0 < 40))
    _ (node_in P g' hg' _ _ hi (by decide : 0 < 40))).mpr
    (congrArg (fun z => advance z P.k i) he)
theorem y_same {g' : Torus n} (hg : g ∈ P.anchors) (hg' : g' ∈ P.anchors)
    (he : g.2 = g'.2) (i : ℕ) (hi : i < 40) : byy P g i = byy P g' i := by
  exact (P.rb _ (node_in P g hg _ _ (by decide : 0 < 40) hi)
    _ (node_in P g' hg' _ _ (by decide : 0 < 40) hi)).mpr
    (congrArg (fun z => advance z P.k i) he)
variable [NeZero n]
theorem x_inj (hg : g ∈ P.anchors) : Set.InjOn (ax P g) {u | u < 40} := by
  intro i hi j hj he
  have eq := (P.ra _ (node_in P g hg _ _ hi (by decide : 0 < 40))
    _ (node_in P g hg _ _ hj (by decide : 0 < 40))).mp he
  change i < 40 at hi
  change j < 40 at hj
  exact (advance_eq g.1 (i:=i) (j:=j) P.pos P.nowrap (by omega) (by omega)).mp eq
theorem y_inj (hg : g ∈ P.anchors) : Set.InjOn (byy P g) {u | u < 40} := by
  intro i hi j hj he
  have eq := (P.rb _ (node_in P g hg _ _ (by decide : 0 < 40) hi)
    _ (node_in P g hg _ _ (by decide : 0 < 40) hj)).mp he
  change i < 40 at hi
  change j < 40 at hj
  exact (advance_eq g.2 (i:=i) (j:=j) P.pos P.nowrap (by omega) (by omega)).mp eq
theorem diag_inj (hg : g ∈ P.anchors) :
    Set.InjOn (diagC P g) {u | 1 ≤ u ∧ u ≤ 40} := by
  intro i hi j hj he
  change 1 ≤ i ∧ i ≤ 40 at hi
  change 1 ≤ j ∧ j ≤ 40 at hj
  have eq := (P.rc _ (node_in P g hg (i-1) 1 (by omega) (by decide))
    _ (node_in P g hg (j-1) 1 (by omega) (by decide))).mp he
  rw [diag,diag,Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hj.1] at eq
  exact (advance_eq _ (i:=i) (j:=j) P.pos P.nowrap (by omega) (by omega)).mp eq
theorem patch (hg : g ∈ P.anchors) (h : Display s M a b c) :
    Patch s (ax P g) (byy P g) (diagC P g) := by
  refine ⟨h.geo,h.few,x_inj P g hg,y_inj P g hg,diag_inj P g hg,?_⟩
  intro i j k hi hj hk hk' hs
  have nh := node_in P g hg i j hi hj
  have mem : node P g i j ∈ M := P.mem _ nh
  have hrow := h.line _ mem
  have ha : a (node P g i j) = ax P g i :=
    (P.ra _ nh _ (node_in P g hg i 0 hi (by decide))).mpr rfl
  have hb : b (node P g i j) = byy P g j :=
    (P.rb _ nh _ (node_in P g hg 0 j (by decide) hj)).mpr rfl
  have hc : c (node P g i j) = diagC P g k := by
    apply (P.rc _ nh _ (node_in P g hg (k-1) 1 (by omega) (by decide))).mpr
    rw [diag,diag,Nat.sub_add_cancel hk,hs]
  rw [ha,hb,hc] at hrow
  obtain ⟨r,hr⟩ := hrow
  refine ⟨⟨r,?_,?_,?_⟩⟩
  · intro u hu hne hz
    have hm : node P g u 0 ∈ M := P.mem _ (node_in P g hg u 0 hu (by decide))
    exact hne (x_inj P g hg hu hi ((hr _ hm).1 hz))
  · intro u hu hne hz
    have hm : node P g 0 u ∈ M := P.mem _ (node_in P g hg 0 u (by decide) hu)
    exact hne (y_inj P g hg hu hj ((hr _ hm).2.1 hz))
  intro u hu hu' hne hz
  have hm : node P g (u-1) 1 ∈ M := P.mem _ (node_in P g hg (u-1) 1 (by omega) (by decide))
  exact hne (diag_inj P g hg ⟨hu,hu'⟩ ⟨hk,hk'⟩ ((hr _ hm).2.2 hz))
theorem spread_axes (hg : g ∈ P.anchors) (h : Display s M a b c)
    {p : Form} (hp : p ∈ C) (hz : Grown p (ax P g) (byy P g) (diagC P g) 40)
    {g' : Torus n} (hg' : g' ∈ P.anchors) (overlap : g.1 = g'.1 ∨ g.2 = g'.2) :
    Grown p (ax P g') (byy P g') (diagC P g') 40 := by
  have hh := patch P g' hg' h
  obtain ⟨q,hq,nq,hgq⟩ := hh.through
  have he : (∀ u < 40, p (ax P g' u) = 0) ∨ (∀ u < 40, p (byy P g' u) = 0) := by
    rcases overlap with h1|h2
    · exact .inl fun u hu => by rw [←x_same P g hg hg' h1 u hu]; exact hz.1 u hu
    exact .inr fun u hu => by rw [←y_same P g hg hg' h2 u hu]; exact hz.2.1 u hu
  obtain ⟨z,rfl⟩ := hh.recover hq nq hgq hp he
  exact ⟨fun u hu => by simp [hgq.1 u hu],fun u hu => by simp [hgq.2.1 u hu],
    fun u hu hu' => by simp [hgq.2.2 u hu hu']⟩
theorem on_axes (h : Display s M a b c) (hg : g ∈ P.anchors) :
    ∃ p ∈ C, p ≠ 0 ∧ ∀ g' ∈ P.anchors,
      (g.1,g'.2) ∈ P.anchors → p (a (P.edge g')) = 0 ∧ p (b (P.edge g')) = 0 := by
  obtain ⟨p,hp,np,hg0⟩ := (patch P g hg h).through
  refine ⟨p,hp,np,fun g' hg' hg'' => ?_⟩
  have h' := spread_axes P g hg h hp hg0 hg'' (.inl rfl)
  have h'' := spread_axes P _ hg'' h hp h' hg' (.inr rfl)
  have he : spot g' P.k 0 0 = g' := by simp [spot,advance]
  exact ⟨by simpa [ax,node,he] using h''.1 0 (by decide),
    by simpa [byy,node,he] using h''.2.1 0 (by decide)⟩
end CapCub101
end
end

/- CapShadow101 -/
section
noncomputable section
namespace CapCub101
open Classical CapNet101 CapHJGrid101
set_option maxHeartbeats 1200000
variable {E : Type} {M : Finset E} {n : ℕ} {a b c : E → Pt} {s : Finset Pt}
variable [NeZero n]
def shadow (A : Finset (Torus n)) (x : ZMod n) := A.filter fun g => (x,g.2) ∈ A
def degree (A : Finset (Torus n)) (y : ZMod n) := (A.filter fun g => g.2 = y).card
theorem deg_eq (A : Finset (Torus n)) (y : ZMod n) :
    (∑ x : ZMod n, if (x,y) ∈ A then 1 else 0) = degree A y := by
  rw [Finset.sum_boole,Nat.cast_id]
  apply Finset.card_nbij (fun x => (x,y))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj he).1
  rintro ⟨x,z⟩ hz
  obtain ⟨hh,rfl⟩ := Finset.mem_filter.mp hz
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,rfl⟩
theorem shadow_sum (A : Finset (Torus n)) :
    ∑ x : ZMod n, (shadow A x).card = ∑ y : ZMod n, (degree A y)^2 := by
  calc
    _ = ∑ x : ZMod n, ∑ g ∈ A, if (x,g.2) ∈ A then (1:ℕ) else 0 := by
      simp [shadow,Finset.sum_boole]
    _ = ∑ g ∈ A, degree A g.2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => deg_eq A g.2
    _ = _ := by
      rw [←Finset.sum_fiberwise_of_maps_to' (s:=A) (t:=Finset.univ)
        (g:=fun g => g.2) (fun _ _ => Finset.mem_univ _) (degree A)]
      simp [degree,sq]
theorem best (A : Finset (Torus n)) (B : ℕ) (h : n^2 ≤ B * A.card) :
    ∃ x : ZMod n, n^2 ≤ B^2 * (shadow A x).card := by
  have sumdeg : A.card = ∑ y : ZMod n, degree A y :=
    Finset.card_eq_sum_card_fiberwise (s:=A) (t:=Finset.univ) (f:=fun g : Torus n => g.2) (fun _ _ => Finset.mem_univ _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod n => 1) (degree A)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    mul_one, ←sumdeg, ←shadow_sum] at cs
  by_contra! bad
  have less := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => bad x)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at less
  have hn : 0 < n := NeZero.pos _
  have contra : (n^2)^2 < (n^2)^2 := calc
    _ ≤ (B*A.card)^2 := Nat.pow_le_pow_left h _
    _ ≤ B^2*(n * ∑ x : ZMod n, (shadow A x).card) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ cs
    _ = n * (B^2 * ∑ x : ZMod n, (shadow A x).card) := by ring
    _ < n * (n * n^2) := Nat.mul_lt_mul_of_pos_left less hn
    _ = _ := by ring
  exact contra.false
omit [NeZero n] in
theorem at_anchor (P : Patches M a b c 40 n) (g : Torus n) (hg : g ∈ P.anchors) :
    g ∈ P.nodes := by
  have he : spot g P.k 0 0 = g := by simp [spot,advance]
  simpa only [he] using node_in P g hg 0 0 (by decide) (by decide)
theorem cover (P : Patches M a b c 40 n) (h : Display s M a b c) (B : ℕ)
    (hb : n^2 ≤ B * P.anchors.card) :
    ∃ p ∈ C, p ≠ 0 ∧ n^2 ≤ B^2 * (M.filter fun e => p (a e) = 0 ∧ p (b e) = 0).card := by
  obtain ⟨x,hx⟩ := best P.anchors B hb
  have ne : (shadow P.anchors x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he,Finset.card_empty,mul_zero] at hx
    exact (pow_pos (NeZero.pos n) 2).not_ge hx
  obtain ⟨g,hg⟩ := ne
  have hrow := (Finset.mem_filter.mp hg).2
  obtain ⟨p,hp,np,all⟩ := on_axes P _ h hrow
  refine ⟨p,hp,np,hx.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn P.edge
  · intro z hz
    obtain ⟨a₁,a₂⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨P.mem _ (at_anchor P z a₁),all z a₁ a₂⟩
  · intro z hz w hw he
    have nz := at_anchor P z (Finset.mem_filter.mp hz).1
    have nw := at_anchor P w (Finset.mem_filter.mp hw).1
    exact Prod.ext ((P.ra _ nz _ nw).mp (congrArg a he)) ((P.rb _ nz _ nw).mp (congrArg b he))
end CapCub101
end
end

/- CapMarkedRows101 -/
section
noncomputable section
namespace CapNoAdd101
open Classical CapCub101 CapVal101 CapChart101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop proper doubleZero)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → Pt} {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ} {e f : Quad V} {i j : V}
def points (S : List V) (Y : V → Pt) := S.toFinset.image Y
theorem in_points (hi : i ∈ S) : Y i ∈ points S Y :=
  Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,rfl⟩
theorem coord (i : Fin 3) : (fun z : Pt => z i) ∈ L := by
  fin_cases i
  · exact ⟨![1,0,0],by ext z; change line _ z = _; simp [line,vec2]⟩
  · exact ⟨![0,1,0],by ext z; change line _ z = _; simp [line,vec2]⟩
  · exact ⟨![0,0,1],by ext z; change line _ z = _; simp [line,vec2]⟩
theorem bracket (x y : Pt) : (fun z : Pt => orient3 z x y) ∈ L := by
  refine ⟨![wedge x y 1 2,-wedge x y 0 2,wedge x y 0 1],?_⟩
  ext z
  change line _ z = _
  simp [line,orient3,vec2]
  ring
theorem inj (h : DistinctPoints S Y) (hi : i ∈ S) (hj : j ∈ S) (he : Y i = Y j) :
    i = j := by
  by_contra hn
  obtain ⟨x,y,hxy⟩ := h.distinct _ hi _ hj hn
  apply hxy
  rw [he]
  unfold wedge
  ring
theorem geo (h : DistinctPoints S Y) : Geo (points S Y) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu⟩ := h.nz i (List.mem_toFinset.mp hi)
    exact ⟨_,coord u,hu⟩
  intro x hx y hy hne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u,v,hn⟩ := h.distinct i (List.mem_toFinset.mp hi) j
    (List.mem_toFinset.mp hj) (fun he => hne (congrArg Y he.symm))
  refine ⟨_,L.sub_mem (L.smul_mem (Y j v) (coord u)) (L.smul_mem (Y j u) (coord v)),?_,?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    unfold wedge at hn
    exact fun he => hn (by linarith)
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
theorem few (h : DistinctPoints S Y) (thin : ThinLines S Y) : Few L (points S Y) 4 := by
  intro t ht l hl nl
  by_contra! large
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (ht hx)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (ht hy)
  have hi' := List.mem_toFinset.mp hi
  have hj' := List.mem_toFinset.mp hj
  have hq := thin i hi' j hj' (fun e => hne (congrArg Y e))
  rw [pop_filter] at hq
  let A := S.filter fun z => decide (orient3 (Y z) (Y i) (Y j) = 0)
  have hsub : t ⊆ A.toFinset.image Y := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (ht hz)
    refine Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hv,decide_eq_true ?_⟩),rfl⟩
    have hset := Finset.insert_subset (ht hx) (Finset.singleton_subset_iff.mpr (ht hy))
    exact linethird (p:=fun z => orient3 z (Y i) (Y j)) ((geo h).sub hset) (Finset.card_eq_two.mpr ⟨_,_,hne,rfl⟩)
      ⟨hl.1,by simp [hl.2 _ hx,hl.2 _ hy]⟩ nl (hl.2 _ hz)
      ⟨bracket (Y i) (Y j),by simp [orient3,wedge]; constructor <;> ring⟩
  exact large.not_ge ((Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (A.toFinset_card_le.trans hq)))
structure Data (S : List V) (E : List (Quad V)) (Y : V → Pt) (q : Quad V → Four V)
    (role : V → Role) : Prop where
  h : FrameGraph S E Y
  thin : ThinLines S Y
  ord : ∀ e ∈ E, Reorder (convert e) (q e)
  roles : ∀ e ∈ E, (q e).Aligned role
theorem Data.mem (H : Data S E Y q role) (he : e ∈ E) : (q e).InList S := by
  have mem' (i) (hi : (q e).Uses i) : i ∈ S := by
    have hv := H.h.g.vertices _ he
    rcases (H.ord _ he).2 i hi with rfl|rfl|rfl|rfl <;> simp [convert] <;> tauto
  exact ⟨mem' _ (.inl rfl),mem' _ (.inr (.inl rfl)),mem' _ (.inr (.inr (.inl rfl))),
    mem' _ (.inr (.inr (.inr rfl)))⟩
theorem Data.same (H : Data S E Y q role) (he : e ∈ E) (hf : f ∈ E)
    (ha : (q e).a = (q f).a) (hb : (q e).b = (q f).b) : e = f := by
  by_contra ne
  have h1 : attends e (q e).a := (H.ord _ he).2 _ (.inl rfl)
  have h2 : attends e (q e).b := (H.ord _ he).2 _ (.inr (.inl rfl))
  have h3 : attends f (q e).a := ha.symm ▸ ((H.ord _ hf).2 _ (.inl rfl) : attends f (q f).a)
  have h4 : attends f (q e).b := hb.symm ▸ ((H.ord _ hf).2 _ (.inr (.inl rfl)) : attends f (q f).b)
  have hab := (H.ord _ he).1.1
  obtain ⟨_,hv,_,hn⟩ := off_survivor H.h he hf ne h3 (inner_of_attends h3 h4 hab)
  obtain ⟨_,_,hc⟩ := collinear_span H.h.g H.h.col he (inner_of_attends h1 h2 hab) hv
  exact hn (span_orient_zero hc)
theorem Data.family (H : Data S E Y q role) : Family E.toFinset S.toFinset
    (fun e => (q e).a) (fun e => (q e).b) (fun e => (q e).c) :=
  ⟨fun _ he => List.mem_toFinset.mpr (H.mem (List.mem_toFinset.mp he)).1,
   fun _ he => List.mem_toFinset.mpr (H.mem (List.mem_toFinset.mp he)).2.1,
   fun _ he => List.mem_toFinset.mpr (H.mem (List.mem_toFinset.mp he)).2.2.1,
   fun _ he _ hf => H.same (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf)⟩
theorem Data.labels (H : Data S E Y q role) (add : Additive S E q role label) :
    Labels E.toFinset (fun e => (q e).a) (fun e => (q e).b) (fun e => (q e).c) label := by
  refine ⟨?_,?_,?_,fun _ he => add.2 _ (List.mem_toFinset.mp he)⟩
  · intro e he f hf
    have he' := List.mem_toFinset.mp he
    have hf' := List.mem_toFinset.mp hf
    exact add.1 _ (H.mem he').1 _ (H.mem hf').1 (by rw [(H.roles _ he').1]; decide)
      ((H.roles _ he').1.trans (H.roles _ hf').1.symm)
  · intro e he f hf
    have he' := List.mem_toFinset.mp he
    have hf' := List.mem_toFinset.mp hf
    exact add.1 _ (H.mem he').2.1 _ (H.mem hf').2.1 (by rw [(H.roles _ he').2.1]; decide)
      ((H.roles _ he').2.1.trans (H.roles _ hf').2.1.symm)
  intro e he f hf
  have he' := List.mem_toFinset.mp he
  have hf' := List.mem_toFinset.mp hf
  exact add.1 _ (H.mem he').2.2.1 _ (H.mem hf').2.2.1 (by rw [(H.roles _ he').2.2.1]; decide)
    ((H.roles _ he').2.2.1.trans (H.roles _ hf').2.2.1.symm)
theorem promote {I : Type} {G : Finset I} {A : Finset V} {a b c : I → V}
    {t n : ℕ} (P : Patches G a b c t n) (H : Family G A a b c)
    (hy : ∀ i ∈ A, ∀ j ∈ A, Y i = Y j → i = j) :
    ∃ R : Patches G (fun e => Y (a e)) (fun e => Y (b e)) (fun e => Y (c e)) t n,
      R.anchors = P.anchors := by
  have eq (f : I → V) (hf : ∀ e ∈ G, f e ∈ A)
      {x y} (hx : x ∈ P.nodes) (hy' : y ∈ P.nodes) :
      Y (f (P.edge x)) = Y (f (P.edge y)) ↔ f (P.edge x) = f (P.edge y) :=
    ⟨hy _ (hf _ (P.mem _ hx)) _ (hf _ (P.mem _ hy')),congrArg Y⟩
  exact ⟨⟨⟨P.nodes,P.edge,P.mem,
    fun _ hx _ hy' => (eq _ H.va hx hy').trans (P.ra _ hx _ hy'),
    fun _ hx _ hy' => (eq _ H.vb hx hy').trans (P.rb _ hx _ hy'),
    fun _ hx _ hy' => (eq _ H.vc hx hy').trans (P.rc _ hx _ hy')⟩,
    P.anchors,P.k,P.pos,P.nowrap,P.valid⟩,rfl⟩
end CapNoAdd101
end
end

/- CapDisplay101 -/
section
noncomputable section
namespace CapNoAdd101
open Classical CapCub101 CapVal101 CapChart101 CapDiagonal101 CapNet101
open CapAD101 (Quad pop proper doubleZero)
open CapBall101 (Four Reorder convert)
set_option maxHeartbeats 1400000
variable {V : Type} {S : List V} {E : List (Quad V)} {Y : V → Pt} {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ} {e f : Quad V} {i j : V}
theorem zero_on (H : Data S E Y q role) (he : e ∈ E) {l : Form} (hl : l ∈ L)
    (ha : l (Y e.a) = 0) (hb : l (Y e.b) = 0) (hi : (q e).Uses i) : l (Y i) = 0 := by
  obtain ⟨u,v,h⟩ := H.h.col _ he i ((H.ord _ he).2 _ hi)
  obtain ⟨f,rfl⟩ := hl
  change line f _ = _ at ha hb ⊢
  unfold line at ha hb ⊢
  simp only [h]
  linear_combination u*ha+v*hb
theorem covered {s : Finset Pt} {a b c z : Pt} (r : Row s a b c) (h : Few L s 4)
    (hz : z ∈ s) (he : r.l z = 0) : z = a ∨ z = b ∨ z = c ∨ z = r.d := by
  let t : Finset Pt := {a,b,c,r.d}
  have hs : t ⊆ s := Finset.insert_subset r.h₁
    (Finset.insert_subset r.h₂ (Finset.insert_subset r.h₃ (Finset.singleton_subset_iff.mpr r.h₄)))
  have hc : t.card = 4 := by simp [t,r.xy,r.xz,r.yz,r.xd,r.yd,r.zd]
  have hu := h _ (Finset.insert_subset hz hs) _ ⟨r.hl,by simp [t,he,r.hₐ,r.hᵦ,r.h𝒸,r.hd]⟩ r.nl
  have hzt : z ∈ t := by
    by_contra hn
    rw [Finset.card_insert_of_notMem hn,hc] at hu
    contradiction
  simpa [t] using hzt
theorem Data.display (H : Data S E Y q role) :
    Display (points S Y) E.toFinset
      (fun e => Y (q e).a) (fun e => Y (q e).b) (fun e => Y (q e).c) := by
  have hgeo := geo H.h.g.points
  have hfew := few H.h.g.points H.thin
  refine ⟨hgeo,hfew,?_⟩
  intro e he
  have he' := List.mem_toFinset.mp he
  have me := H.mem he'
  have ne := (H.ord _ he').1
  obtain ⟨l,hl,nl,h1,h2⟩ := lineThrough (Y e.a) (Y e.b)
  have hz := fun {i} => zero_on (i:=i) H he' hl h1 h2
  have dist {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      Y i ≠ Y j := fun eq => hne (inj H.h.g.points hi hj eq)
  let r : Row (points S Y) (Y (q e).a) (Y (q e).b) (Y (q e).c) :=
    ⟨l,Y (q e).d,hl,nl,in_points me.1,in_points me.2.1,in_points me.2.2.1,in_points me.2.2.2,
      dist me.1 me.2.1 ne.1,dist me.1 me.2.2.1 ne.2.1,
      dist me.2.1 me.2.2.1 ne.2.2.2.1,dist me.1 me.2.2.2 ne.2.2.1,
      dist me.2.1 me.2.2.2 ne.2.2.2.2.1,dist me.2.2.1 me.2.2.2 ne.2.2.2.2.2,
      hz (.inl rfl),hz (.inr (.inl rfl)),hz (.inr (.inr (.inl rfl))),hz (.inr (.inr (.inr rfl)))⟩
  refine ⟨r,fun f hf => ?_⟩
  have mf := H.mem (List.mem_toFinset.mp hf)
  have hv (i : V) (hi : i ∈ S) (hi' : r.l (Y i) = 0) :
      i = (q e).a ∨ i = (q e).b ∨ i = (q e).c ∨ i = (q e).d := by
    rcases covered r hfew (in_points hi) hi' with a|b|c|d
    · exact .inl (inj H.h.g.points hi me.1 a)
    · exact .inr (.inl (inj H.h.g.points hi me.2.1 b))
    · exact .inr (.inr (.inl (inj H.h.g.points hi me.2.2.1 c)))
    exact .inr (.inr (.inr (inj H.h.g.points hi me.2.2.2 d)))
  obtain ⟨ha,hb,hc,hd⟩ := H.roles _ he'
  obtain ⟨ha',hb',hc',_⟩ := H.roles _ (List.mem_toFinset.mp hf)
  refine ⟨fun hfa => ?_,fun hfb => ?_,fun hfc => ?_⟩
  · have := hv _ mf.1 hfa
    exact congrArg Y (show (q f).a = (q e).a by grind)
  · have := hv _ mf.2.1 hfb
    exact congrArg Y (show (q f).b = (q e).b by grind)
  have := hv _ mf.2.2.1 hfc
  exact congrArg Y (show (q f).c = (q e).c by grind)
theorem Data.double (H : Data S E Y q role) (he : e ∈ E) {p : Form}
    (hz : p (Y (q e).a) = 0 ∧ p (Y (q e).b) = 0) :
    doubleZero (fun i => p (Y i) = 0) e := by
  have h1 : attends e (q e).a := (H.ord _ he).2 _ (.inl rfl)
  have h2 : attends e (q e).b := (H.ord _ he).2 _ (.inr (.inl rfl))
  rcases inner_of_attends h1 h2 (H.ord _ he).1.1 with h|h
  · exact ⟨_,h,hz⟩
  exact ⟨_,h,hz.2,hz.1⟩
theorem many (J : ℕ) :
    ∃ B M : ℕ, 0 < B ∧ ∀ {S : List V} {E : List (Quad V)} {Y : V → Pt}
        {q : Quad V → Four V} {role : V → Role} {label : V → ℂ × ℂ},
      Data S E Y q role → Additive S E q role label → M ≤ S.length →
      S.length^2 ≤ J * E.length →
      ∃ p ∈ C, p ≠ 0 ∧ S.length^2 ≤ B^2 * pop E (doubleZero (fun i => p (Y i) = 0)) := by
  obtain ⟨B,M,hb,pack⟩ := patches (E:=Quad V) (V:=V) (U:=ℂ × ℂ) 40 J
  refine ⟨B,M+1,hb,?_⟩
  intro S E Y q role label H add size dense
  have hv := List.toFinset_card_of_nodup H.h.nv
  have he := List.toFinset_card_of_nodup H.h.nd
  obtain ⟨P,hP⟩ := pack H.family (H.labels add) (by omega) (by rwa [he,hv])
  have hs : 0 < S.toFinset.card := by omega
  let _ : NeZero (128*S.toFinset.card) := ⟨by positivity⟩
  obtain ⟨R,hR⟩ := promote (Y:=Y) P H.family
    (fun _ hi _ hj => inj H.h.g.points (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  obtain ⟨p,hp,np,large⟩ := cover R H.display B (by rwa [hR])
  refine ⟨p,hp,np,?_⟩
  rw [pop_filter]
  apply le_trans (Nat.pow_le_pow_left (show S.length ≤ 128 * S.toFinset.card by omega) _)
  apply large.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro e hx
  obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
  have e' := List.mem_toFinset.mp hx'
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨e',decide_eq_true (H.double e' hx'')⟩)
end CapNoAdd101
end
end

